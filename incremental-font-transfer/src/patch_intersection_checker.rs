//! Lightweight IFT patch intersection checking.

use read_fonts::{collections::IntSet, FontRef, ReadError};

use crate::patchmap::{
    entry_subset_intersects, ChildMatchMode, DesignSpace, Entry, FeatureSet, IftTable, PatchMap,
    SubsetDefinition,
};

/// Checks whether an IFT-encoded font has any patches intersecting a [`SubsetDefinition`].
#[derive(Clone, Debug, Default)]
pub struct PatchIntersectionChecker {
    /// Codepoints from checked, childless, codepoint-only entries across both tables.
    unconditional_codepoints: IntSet<u32>,
    /// Feature tags from checked, childless, feature-tag-only entries across both tables.
    unconditional_feature_tags: FeatureSet,
    /// Design space ranges from checked, childless, design-space-only entries across both tables.
    unconditional_design_space: DesignSpace,
    tables: [Vec<IntersectionEntry>; 2],
}

impl PatchIntersectionChecker {
    /// Decodes the IFT and IFTX patch mappings found in `font`.
    pub fn new(font: &FontRef) -> Result<Self, ReadError> {
        Ok(PatchMap::new(font)?.into())
    }

    /// Returns `true` if [`PatchMap::intersecting_patches`] would return any patches for
    /// `subset_definition`.
    pub fn has_intersecting_patches(&self, subset_definition: &SubsetDefinition) -> bool {
        self.unconditional_codepoints
            .intersects_set(&subset_definition.codepoints)
            || feature_sets_intersect(
                &self.unconditional_feature_tags,
                &subset_definition.feature_tags,
            )
            || design_spaces_intersect(
                &self.unconditional_design_space,
                &subset_definition.design_space,
            )
            || self
                .tables
                .iter()
                .any(|entries| has_intersecting_entries(entries, subset_definition))
    }
}

impl From<PatchMap> for PatchIntersectionChecker {
    fn from(patch_map: PatchMap) -> Self {
        let mut unconditional_codepoints = IntSet::empty();
        let mut unconditional_feature_tags = FeatureSet::empty();
        let mut unconditional_design_space = DesignSpace::empty();
        let tables = patch_map.tables.map(|table| {
            let mut entries = entries_from_table(table);
            collect_unconditional_codepoints(&mut entries, &mut unconditional_codepoints);
            collect_unconditional_feature_tags(&mut entries, &mut unconditional_feature_tags);
            collect_unconditional_design_space(&mut entries, &mut unconditional_design_space);
            if entries.iter().all(|e| !e.should_check) {
                entries.clear();
            }
            entries
        });

        Self {
            unconditional_codepoints,
            unconditional_feature_tags,
            unconditional_design_space,
            tables,
        }
    }
}

fn entries_from_table(table: Option<IftTable>) -> Vec<IntersectionEntry> {
    let mut entries: Vec<IntersectionEntry> = table
        .map(|t| t.entries.into_iter().map(IntersectionEntry::from).collect())
        .unwrap_or_default();
    promote_disjunctive_children(&mut entries);
    skip_covered_entries(&mut entries);
    entries
}

/// Replaces top-level checks on accept-all entries that have disjunctive children with
/// direct top-level checks on those children.
fn promote_disjunctive_children(mut entries: &mut [IntersectionEntry]) {
    // Walk back to front via `split_last_mut`: children always have lower indices per
    // `PatchMap::new`, so this gives disjoint mutable access to `prior` while collapsing chained
    // disjunctive entries in a single pass.
    while let Some((entry, prior)) = entries.split_last_mut() {
        let should_promote = entry.should_check
            && entry.accepts_all_subsets()
            && entry.child_match_mode == ChildMatchMode::Disjunctive
            && !entry.child_indices.is_empty();
        if should_promote {
            entry.should_check = false;
            for &child_index in &entry.child_indices {
                if let Some(child) = prior.get_mut(child_index) {
                    child.should_check = true;
                }
            }
        }
        entries = prior;
    }
}

/// Skips top-level checks on entries whose match condition is already implied by earlier
/// checked entries.
fn skip_covered_entries(entries: &mut [IntersectionEntry]) {
    // `is_covered[i]` tracks whether matching `entries[i]` guarantees that some entry at
    // index <= i with `should_check == true` also matches. Walk front to back since children
    // always have lower indices per `PatchMap::new`, so every child's coverage is finalized
    // before its parent is visited (including disjunctive entries whose children were promoted).
    let mut is_covered = Vec::with_capacity(entries.len());
    for entry in entries.iter_mut() {
        let covered_by_children = is_covered_by_children(entry, &is_covered);
        if covered_by_children {
            entry.should_check = false;
        }
        is_covered.push(covered_by_children || entry.should_check);
    }
}

fn is_covered_by_children(entry: &IntersectionEntry, is_covered: &[bool]) -> bool {
    if entry.child_indices.is_empty() {
        return false;
    }
    let child_covered = |&i: &usize| is_covered.get(i).copied().unwrap_or(false);
    match entry.child_match_mode {
        ChildMatchMode::Conjunctive => entry.child_indices.iter().any(child_covered),
        ChildMatchMode::Disjunctive => entry.child_indices.iter().all(child_covered),
    }
}

/// Folds checked, childless, codepoint-only entries into `unconditional_codepoints` and
/// disables their top-level checks.
fn collect_unconditional_codepoints(
    entries: &mut [IntersectionEntry],
    unconditional_codepoints: &mut IntSet<u32>,
) {
    for entry in entries {
        if entry.should_check && entry.is_codepoints_only() {
            unconditional_codepoints.union(&entry.subset_definition.codepoints);
            entry.should_check = false;
        }
    }
}

/// Folds checked, childless, feature-tag-only entries into `unconditional_feature_tags` and
/// disables their top-level checks.
fn collect_unconditional_feature_tags(
    entries: &mut [IntersectionEntry],
    unconditional_feature_tags: &mut FeatureSet,
) {
    for entry in entries {
        if entry.should_check && entry.is_feature_tags_only() {
            unconditional_feature_tags.union(&entry.subset_definition.feature_tags);
            entry.should_check = false;
        }
    }
}

fn feature_sets_intersect(a: &FeatureSet, b: &FeatureSet) -> bool {
    if a.is_empty() || b.is_empty() {
        return false;
    }
    match (a, b) {
        (FeatureSet::All, _) | (_, FeatureSet::All) => true,
        (FeatureSet::Set(a), FeatureSet::Set(b)) => a.intersection(b).next().is_some(),
    }
}

/// Folds checked, childless, design-space-only entries into `unconditional_design_space` and
/// disables their top-level checks.
fn collect_unconditional_design_space(
    entries: &mut [IntersectionEntry],
    unconditional_design_space: &mut DesignSpace,
) {
    for entry in entries {
        if entry.should_check && entry.is_design_space_only() {
            unconditional_design_space.union(&entry.subset_definition.design_space);
            entry.should_check = false;
        }
    }
}

fn design_spaces_intersect(a: &DesignSpace, b: &DesignSpace) -> bool {
    if a.is_empty() || b.is_empty() {
        return false;
    }
    match (a, b) {
        (DesignSpace::All, _) | (_, DesignSpace::All) => true,
        (DesignSpace::Ranges(a), DesignSpace::Ranges(b)) => {
            let (smaller, larger) = if a.len() <= b.len() { (a, b) } else { (b, a) };
            smaller.iter().any(|(tag, a_ranges)| {
                larger
                    .get(tag)
                    .is_some_and(|b_ranges| a_ranges.intersection(b_ranges).next().is_some())
            })
        }
    }
}

fn has_intersecting_entries(
    entries: &[IntersectionEntry],
    subset_definition: &SubsetDefinition,
) -> bool {
    if entries.is_empty() {
        return false;
    }
    let mut cache = IntersectionCache::new(entries, subset_definition);
    entries
        .iter()
        .enumerate()
        .filter(|(_, entry)| entry.should_check)
        .any(|(order, _)| cache.intersects(order))
}

#[derive(Clone, Debug)]
struct IntersectionEntry {
    subset_definition: SubsetDefinition,
    child_indices: Vec<usize>,
    child_match_mode: ChildMatchMode,
    /// Whether to evaluate this entry directly during top-level intersection checks.
    ///
    /// Entries with `false` may still be evaluated when referenced via `child_indices`.
    should_check: bool,
}

struct IntersectionCache<'a> {
    target_subset_definition: &'a SubsetDefinition,
    entries: &'a [IntersectionEntry],
    intersects: Vec<Option<bool>>,
}

impl<'a> IntersectionCache<'a> {
    fn new(
        entries: &'a [IntersectionEntry],
        target_subset_definition: &'a SubsetDefinition,
    ) -> Self {
        Self {
            target_subset_definition,
            entries,
            intersects: vec![None; entries.len()],
        }
    }

    fn intersects(&mut self, index: usize) -> bool {
        if let Some(&Some(result)) = self.intersects.get(index) {
            return result;
        }

        let Some(entry) = self.entries.get(index) else {
            return false;
        };

        let result = self.compute_intersection(entry);
        if let Some(slot) = self.intersects.get_mut(index) {
            *slot = Some(result);
        }
        result
    }

    fn compute_intersection(&mut self, entry: &IntersectionEntry) -> bool {
        if !entry.intersects(self.target_subset_definition) {
            return false;
        }

        if entry.child_indices.is_empty() {
            return true;
        }

        match entry.child_match_mode {
            ChildMatchMode::Conjunctive => self.all_children_intersect(entry),
            ChildMatchMode::Disjunctive => self.some_children_intersect(entry),
        }
    }

    fn all_children_intersect(&mut self, entry: &IntersectionEntry) -> bool {
        for child_index in entry.child_indices.iter() {
            // RECURSION_BOUNDED: child_indices depth is bounded by MAX_RECURSION_DEPTH during PatchMap::new.
            if !self.intersects(*child_index) {
                return false;
            }
        }
        true
    }

    fn some_children_intersect(&mut self, entry: &IntersectionEntry) -> bool {
        for child_index in entry.child_indices.iter() {
            // RECURSION_BOUNDED: child_indices depth is bounded by MAX_RECURSION_DEPTH during PatchMap::new.
            if self.intersects(*child_index) {
                return true;
            }
        }
        false
    }
}

impl From<Entry> for IntersectionEntry {
    fn from(entry: Entry) -> Self {
        Self {
            subset_definition: entry.subset_definition,
            child_indices: entry.child_indices,
            child_match_mode: entry.child_match_mode,
            should_check: !entry.ignored,
        }
    }
}

impl IntersectionEntry {
    fn intersects(&self, subset_definition: &SubsetDefinition) -> bool {
        entry_subset_intersects(&self.subset_definition, subset_definition)
    }

    /// Returns `true` if `self.intersects(target)` is `true` for every possible `target`
    /// (including [`SubsetDefinition::empty`]).
    ///
    /// In IFT, an empty dimension in an entry acts as a wildcard matching all target subsets.
    fn accepts_all_subsets(&self) -> bool {
        self.subset_definition.codepoints.is_empty()
            && self.subset_definition.feature_tags.is_empty()
            && self.subset_definition.design_space.is_empty()
    }

    fn is_codepoints_only(&self) -> bool {
        self.child_indices.is_empty()
            && !self.subset_definition.codepoints.is_empty()
            && self.subset_definition.feature_tags.is_empty()
            && self.subset_definition.design_space.is_empty()
    }

    fn is_feature_tags_only(&self) -> bool {
        self.child_indices.is_empty()
            && self.subset_definition.codepoints.is_empty()
            && !self.subset_definition.feature_tags.is_empty()
            && self.subset_definition.design_space.is_empty()
    }

    fn is_design_space_only(&self) -> bool {
        self.child_indices.is_empty()
            && self.subset_definition.codepoints.is_empty()
            && self.subset_definition.feature_tags.is_empty()
            && !self.subset_definition.design_space.is_empty()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use font_test_data as test_data;
    use font_test_data::ift::child_indices;
    use font_types::Uint24;
    use read_fonts::tables::ift::{IFTX_TAG, IFT_TAG};
    use read_fonts::FontRef;
    use write_fonts::FontBuilder;

    fn create_ift_font(font: FontRef, ift: Option<&[u8]>, iftx: Option<&[u8]>) -> Vec<u8> {
        let mut builder = FontBuilder::default();
        if let Some(bytes) = ift {
            builder.add_raw(IFT_TAG, bytes);
        }
        if let Some(bytes) = iftx {
            builder.add_raw(IFTX_TAG, bytes);
        }
        builder.copy_missing_tables(font);
        builder.build()
    }

    #[test]
    fn default_has_no_intersecting_patches() {
        assert!(
            !PatchIntersectionChecker::default().has_intersecting_patches(&SubsetDefinition::all())
        );
    }

    #[test]
    fn new_propagates_malformed_table_error() {
        let mut builder = child_indices();
        builder.write_at("entries[6]_child", Uint24::new(6));

        let font_bytes = create_ift_font(
            FontRef::new(test_data::ift::IFT_BASE).unwrap(),
            Some(&builder),
            None,
        );
        let font = FontRef::new(&font_bytes).unwrap();

        assert_eq!(
            PatchIntersectionChecker::new(&font).unwrap_err(),
            ReadError::MalformedData("Child index must refer to only prior entries.")
        );
    }
}
