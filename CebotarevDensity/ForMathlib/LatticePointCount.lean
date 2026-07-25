module

public import CebotarevDensity.ForMathlib.IndexImageCount

/-!
# Effective lattice-point count with a Lipschitz-boundary error term

The effective (with explicit `O(tᵈ⁻¹)` rate) strengthening of `tendsto_card_div_pow_atTop_volume`:
for a bounded measurable region whose boundary is covered by finitely many Lipschitz images of the
unit cube, the number of points of the scaled integer lattice inside the region equals the volume
times `nᵈ` up to `O(nᵈ⁻¹)`.

Following Lang, GTM 110 Ch. VI §3 Theorem 3 (p. 129) and Widmer / Gun–Ramaré–Sivaraman: the count
differs from `vol(s)·nᵈ` by at most the number of grid cells of the `n⁻¹ℤ^ι` grid meeting the
frontier `∂s` (`abs_card_inter_sub_volume_mul_pow_le`); that count is `O(nᵈ⁻¹)` because `∂s` is a
finite union of Lipschitz images of `[0,1]ᵈ⁻¹` (`ncard_index_image_frontier_le`, in
`IndexImageCount.lean`).

## Main results

* `Chebotarev.exists_card_inter_smul_lattice_sub_volume_mul_pow_le`: the terminal export.
* `Chebotarev.abs_card_inter_sub_volume_mul_pow_le`: the per-scale boundary-cell estimate.

## References

* Serge Lang, *Algebraic Number Theory*, 2nd ed., GTM 110, Springer 1994, Ch. V §2 and Ch. VI §3.
* S. Gun, O. Ramaré, J. Sivaraman, *Counting ideals in ray classes*, J. Number Theory 243 (2023)
  §3.3–3.5, after K. Debaene.
-/

open Submodule Pointwise MeasureTheory Set BoxIntegral BoxIntegral.unitPartition

open scoped NNReal

namespace Chebotarev

@[expose] public section

section Sublemmas

variable {ι : Type*}

/-- If a closed box meets `s` but is not contained in `s`, its tag lies in the image of the
frontier of `s` under `index n`: the box, being connected, cannot split between the interior
and the exterior of `s` without crossing the frontier. -/
lemma index_mem_image_frontier_of_box_meet_not_subset {n : ℕ} [NeZero n]
    {s : Set (ι → ℝ)} {ν : ι → ℤ} (hmeet : ((box n ν : Set (ι → ℝ)) ∩ s).Nonempty)
    (hnsub : ¬ (box n ν : Set (ι → ℝ)) ⊆ s) : ν ∈ index n '' frontier s := by
  have hconn : IsPreconnected (box n ν : Set (ι → ℝ)) := by
    rw [BoxIntegral.Box.coe_eq_pi]
    exact (convex_pi fun _ _ ↦ convex_Ioc _ _).isPreconnected
  rw [Set.not_subset] at hnsub
  obtain ⟨xc, hxcb, hxcs⟩ := hnsub
  by_contra hcon
  have hcon' : (box n ν : Set (ι → ℝ)) ∩ frontier s = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨hxb, hxf⟩
    exact hcon ⟨x, hxf, mem_box_iff_index.mp hxb⟩
  have hsplit : (box n ν : Set (ι → ℝ)) ⊆ interior s ∪ (closure s)ᶜ := by
    intro x hx
    by_contra hxc
    rw [Set.mem_union, not_or, Set.notMem_compl_iff] at hxc
    exact (Set.eq_empty_iff_forall_notMem.mp hcon' x) ⟨hx, hxc.2, hxc.1⟩
  rcases hconn.subset_or_subset isOpen_interior isClosed_closure.isOpen_compl
    (disjoint_compl_right_iff_subset.mpr (interior_subset.trans subset_closure)) hsplit
    with hsub | hsub
  · exact hxcs (interior_subset (hsub hxcb))
  · obtain ⟨x, hxb, hxs⟩ := hmeet
    exact (hsub hxb) (subset_closure hxs)

/-- The number of scaled-lattice points `n⁻¹·ℤ^ι` lying in `s` equals the number of grid
indices `ν` whose box-tag `tag n ν` lands in `s`. -/
lemma natCard_inter_smul_span_eq_ncard_setOf_tag_mem [Finite ι] {n : ℕ} [NeZero n]
    (s : Set (ι → ℝ)) :
    Nat.card ↑(s ∩ (n : ℝ)⁻¹ • span ℤ (Set.range (Pi.basisFun ℝ ι)))
      = {ν : ι → ℤ | tag n ν ∈ s}.ncard := by
  have : Fintype ι := Fintype.ofFinite ι
  have himg : index n '' (s ∩ (n : ℝ)⁻¹ • span ℤ (Set.range (Pi.basisFun ℝ ι)))
      = {ν : ι → ℤ | tag n ν ∈ s} := by
    ext ν
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · rintro ⟨x, ⟨hxs, hxL⟩, rfl⟩
      rwa [tag_index_eq_self_of_mem_smul_span n hxL]
    · intro hν
      exact ⟨tag n ν, ⟨hν, tag_mem_smul_span n ν⟩, index_tag n ν⟩
  rw [Nat.card_coe_set_eq, ← himg]
  refine (Set.InjOn.ncard_image ?_).symm
  intro x hx y hy h
  exact eq_of_mem_smul_span_of_index_eq_index n hx.2 hy.2 h

/-- The grid indices whose closed box meets a bounded `s` inject into `index n '' s`, hence
form a finite set. -/
lemma setFinite_setOf_box_meet_nonempty [Finite ι] {n : ℕ} [NeZero n] {s : Set (ι → ℝ)}
    (hbdd : Bornology.IsBounded s) :
    {ν : ι → ℤ | ((box n ν : Set (ι → ℝ)) ∩ s).Nonempty}.Finite := by
  refine (setFinite_index_image_of_isBounded n hbdd).subset ?_
  rintro ν ⟨x, hxb, hxs⟩
  exact ⟨x, hxs, mem_box_iff_index.mp hxb⟩

variable [Fintype ι]

private lemma measureReal_biUnion_box (n : ℕ) [NeZero n] (t : Finset (ι → ℤ)) :
    volume.real (⋃ ν ∈ t, (box n ν : Set (ι → ℝ))) = t.card / (n : ℝ) ^ Fintype.card ι := by
  have hvol_box : ∀ ν : ι → ℤ,
      volume.real (box n ν : Set (ι → ℝ)) = 1 / (n : ℝ) ^ Fintype.card ι := by
    intro ν
    rw [measureReal_def, volume_box]
    simp
  rw [measureReal_biUnion_finset (fun ν _ ν' _ h ↦ disjoint.mp h)
    (fun ν _ ↦ (box n ν).measurableSet_coe) (fun ν _ ↦ (box n ν).isBounded.measure_lt_top.ne)]
  simp_rw [hvol_box]
  rw [Finset.sum_const, nsmul_eq_mul]
  ring

/-- Lower bound in the count↔volume sandwich: the grid cells whose closed box lies entirely
inside a measurable finite-volume `s` number at most `vol(s)·nᵈ`. -/
lemma ncard_setOf_box_subset_le_measureReal_mul_pow {n : ℕ} [NeZero n] {s : Set (ι → ℝ)}
    (hmeas : MeasurableSet s) (hvs : volume s ≠ ⊤) :
    ({ν : ι → ℤ | (box n ν : Set (ι → ℝ)) ⊆ s}.ncard : ℝ)
      ≤ volume.real s * (n : ℝ) ^ Fintype.card ι := by
  have hnpow : (0 : ℝ) < (n : ℝ) ^ Fintype.card ι :=
    pow_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)) _
  have hFin : {ν : ι → ℤ | (box n ν : Set (ι → ℝ)) ⊆ s}.Finite :=
    setFinite_index n hmeas.nullMeasurableSet hvs
  have hsub : (⋃ ν ∈ hFin.toFinset, (box n ν : Set (ι → ℝ))) ⊆ s :=
    Set.iUnion₂_subset fun ν hν ↦ hFin.mem_toFinset.mp hν
  have hle := measureReal_mono hsub hvs
  rw [measureReal_biUnion_box n hFin.toFinset, (Set.ncard_eq_toFinset_card _ hFin).symm,
    div_le_iff₀ hnpow] at hle
  exact hle

/-- Upper bound in the count↔volume sandwich: the grid cells whose closed box meets a bounded
`s` number at least `vol(s)·nᵈ`. -/
lemma measureReal_mul_pow_le_ncard_setOf_box_meet {n : ℕ} [NeZero n] {s : Set (ι → ℝ)}
    (hbdd : Bornology.IsBounded s) :
    volume.real s * (n : ℝ) ^ Fintype.card ι
      ≤ ({ν : ι → ℤ | ((box n ν : Set (ι → ℝ)) ∩ s).Nonempty}.ncard : ℝ) := by
  have hnpow : (0 : ℝ) < (n : ℝ) ^ Fintype.card ι :=
    pow_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)) _
  have hFin : {ν : ι → ℤ | ((box n ν : Set (ι → ℝ)) ∩ s).Nonempty}.Finite :=
    setFinite_setOf_box_meet_nonempty hbdd
  have hsub : s ⊆ ⋃ ν ∈ hFin.toFinset, (box n ν : Set (ι → ℝ)) := by
    intro x hxs
    refine Set.mem_iUnion₂.mpr ⟨index n x, hFin.mem_toFinset.mpr ?_, mem_box_iff_index.mpr rfl⟩
    exact ⟨x, mem_box_iff_index.mpr rfl, hxs⟩
  have hfinU : volume (⋃ ν ∈ hFin.toFinset, (box n ν : Set (ι → ℝ))) ≠ ⊤ :=
    ((measure_biUnion_finset_le _ _).trans_lt
      (ENNReal.sum_lt_top.mpr fun ν _ ↦ (box n ν).isBounded.measure_lt_top)).ne
  have hle := measureReal_mono hsub hfinU
  rw [measureReal_biUnion_box n hFin.toFinset, (Set.ncard_eq_toFinset_card _ hFin).symm,
    le_div_iff₀ hnpow] at hle
  exact hle

/-- **Count ↔ volume bridge.** The number of points of `n⁻¹ℤ^ι` in a bounded measurable `s`
differs from `vol(s)·nᵈ` by at most the number of grid cells meeting `∂s`. This is the
effective form of the sandwich behind `tendsto_card_div_pow_atTop_volume`. -/
theorem abs_card_inter_sub_volume_mul_pow_le {s : Set (ι → ℝ)}
    (hbdd : Bornology.IsBounded s) (hmeas : MeasurableSet s) {n : ℕ} (hn : 1 ≤ n) :
    |(Nat.card ↑(s ∩ (n : ℝ)⁻¹ • span ℤ (Set.range (Pi.basisFun ℝ ι))) : ℝ)
        - volume.real s * (n : ℝ) ^ Fintype.card ι|
      ≤ (index n '' frontier s).ncard := by
  have : NeZero n := ⟨Nat.one_le_iff_ne_zero.mp hn⟩
  have hvs : volume s ≠ ⊤ := hbdd.measure_lt_top.ne
  let Inside : Set (ι → ℤ) := {ν | (box n ν : Set (ι → ℝ)) ⊆ s}
  let Meet : Set (ι → ℤ) := {ν | ((box n ν : Set (ι → ℝ)) ∩ s).Nonempty}
  let Bd : Set (ι → ℤ) := index n '' frontier s
  let Tag : Set (ι → ℤ) := {ν | tag n ν ∈ s}
  -- the three inputs, each now its own lemma
  have hcount : Nat.card ↑(s ∩ (n : ℝ)⁻¹ • span ℤ (Set.range (Pi.basisFun ℝ ι))) = Tag.ncard :=
    natCard_inter_smul_span_eq_ncard_setOf_tag_mem s
  have hvol_lower : (Inside.ncard : ℝ) ≤ volume.real s * (n : ℝ) ^ Fintype.card ι :=
    ncard_setOf_box_subset_le_measureReal_mul_pow hmeas hvs
  have hvol_upper : volume.real s * (n : ℝ) ^ Fintype.card ι ≤ (Meet.ncard : ℝ) :=
    measureReal_mul_pow_le_ncard_setOf_box_meet hbdd
  -- the combinatorial sandwich `Inside ⊆ Tag ⊆ Meet ⊆ Inside ∪ Bd`
  have hInsideFin : Inside.Finite := setFinite_index n hmeas.nullMeasurableSet hvs
  have hBdFin : Bd.Finite :=
    setFinite_index_image_of_isBounded n (hbdd.closure.subset frontier_subset_closure)
  have hMeetFin : Meet.Finite := setFinite_setOf_box_meet_nonempty hbdd
  have hIT : Inside ⊆ Tag := fun ν hν ↦ hν (tag_mem n ν)
  have hTM : Tag ⊆ Meet := fun ν hν ↦ ⟨tag n ν, tag_mem n ν, hν⟩
  have hMIB : Meet ⊆ Inside ∪ Bd := by
    intro ν hν
    by_cases hsub : (box n ν : Set (ι → ℝ)) ⊆ s
    · exact Or.inl hsub
    · exact Or.inr (index_mem_image_frontier_of_box_meet_not_subset hν hsub)
  have hITr : (Inside.ncard : ℝ) ≤ (Tag.ncard : ℝ) := by
    exact_mod_cast Set.ncard_le_ncard hIT (hMeetFin.subset hTM)
  have hTMr : (Tag.ncard : ℝ) ≤ (Meet.ncard : ℝ) := by
    exact_mod_cast Set.ncard_le_ncard hTM hMeetFin
  have hMIBr : (Meet.ncard : ℝ) ≤ (Inside.ncard : ℝ) + (Bd.ncard : ℝ) := by
    exact_mod_cast (Set.ncard_le_ncard hMIB (hInsideFin.union hBdFin)).trans
      (Set.ncard_union_le _ _)
  rw [hcount, abs_le]
  exact ⟨by linarith, by linarith⟩

end Sublemmas

/-- **Effective lattice-point count (Lang GTM 110 Ch. V §2 / p. 129; Gun–Ramaré–Sivaraman,
*Counting ideals in ray classes*, J. Number Theory 243 (2023) §3.3–3.5, after Debaene).**
For a bounded measurable set `s ⊆ ι → ℝ` whose frontier is covered by finitely many
Lipschitz images of the unit cube `[0,1]^{d-1}` (`d = #ι`), the number of points of the
scaled integer lattice `n⁻¹·ℤ^ι` lying in `s` equals `vol(s)·nᵈ` up to an error `O(nᵈ⁻¹)`.
This is the effective form of `tendsto_card_div_pow_atTop_volume` (whose conclusion is the
rate-free limit `card / nᵈ → vol s`). -/
theorem exists_card_inter_smul_lattice_sub_volume_mul_pow_le
    {ι : Type*} [Fintype ι] (s : Set (ι → ℝ))
    (hbdd : Bornology.IsBounded s) (hmeas : MeasurableSet s)
    (hlip : ∃ (m : ℕ) (M : ℝ≥0) (φ : Fin m → (Fin (Fintype.card ι - 1) → ℝ) → (ι → ℝ)),
      (∀ j, LipschitzWith M (φ j)) ∧ frontier s ⊆ ⋃ j, φ j '' Set.Icc 0 1) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      |(Nat.card ↑(s ∩ (n : ℝ)⁻¹ • span ℤ (Set.range (Pi.basisFun ℝ ι))) : ℝ)
          - volume.real s * (n : ℝ) ^ Fintype.card ι|
        ≤ C * (n : ℝ) ^ (Fintype.card ι - 1) := by
  obtain ⟨m, M, φ, hφ, hcov⟩ := hlip
  refine ⟨(m * (2 * ⌈(M : ℝ)⌉₊ + 1) ^ Fintype.card ι * 2 ^ (Fintype.card ι - 1) : ℕ),
    fun n hn ↦ ?_⟩
  refine (abs_card_inter_sub_volume_mul_pow_le hbdd hmeas hn).trans ?_
  refine (Nat.cast_le.mpr (ncard_index_image_frontier_le hφ hcov hn)).trans ?_
  exact le_of_eq (by push_cast; ring)


end

end Chebotarev
