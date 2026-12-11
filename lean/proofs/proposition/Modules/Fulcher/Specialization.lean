import Mathlib

namespace FreeProductSpecialization

open MvPolynomial

/-- One assignment avoids the zero set of each polynomial in a finite family. -/
theorem exists_common_nonzero {K σ ι : Type} [Field K] [Infinite K] [Fintype ι]
    (p : ι → MvPolynomial σ K) (hp : ∀ i, p i ≠ 0) :
    ∃ x : σ → K, ∀ i, eval x (p i) ≠ 0 := by
  classical
  let P := ∏ i, p i
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hp i)
  by_contra h
  push Not at h
  apply hP
  apply MvPolynomial.funext
  intro x
  obtain ⟨i, hi⟩ := h x
  change eval x (∏ i, p i) = eval x 0
  rw [MvPolynomial.eval_prod, map_zero]
  exact Finset.prod_eq_zero (Finset.mem_univ i) hi

/-- The entries of one matrix over an algebraic extension lie in a finite subextension. -/
theorem finite_field_of_entries {K L ι : Type} [Field K] [Field L] [Algebra K L]
    [Algebra.IsIntegral K L] [Finite ι] (entries : ι → L) :
    ∃ E : IntermediateField K L, FiniteDimensional K E ∧ ∀ i, entries i ∈ E := by
  let S := Set.range entries
  have : Finite S := Set.finite_range entries |>.to_subtype
  exact ⟨IntermediateField.adjoin K S, inferInstance,
    fun i => IntermediateField.subset_adjoin K S ⟨i, rfl⟩⟩

/-- The coordinate-wise embedding of a matrix into an extension field preserves its rank. -/
theorem rank_map_algebraMap {K L m n : Type} [Field K] [Field L] [Algebra K L]
    [Fintype m] [Fintype n] (M : Matrix m n K) :
    (M.map (algebraMap K L)).rank = M.rank := by
  classical
  let φ : (m → K) →ₗ[K] (m → L) := Pi.algebraMap m K L
  let P := Submodule.span K (Set.range M.col)
  let b := Module.finBasis K P
  let v : Fin (Module.finrank K P) → m → K := P.subtype ∘ b
  have hv : LinearIndependent K v :=
    b.linearIndependent.map' P.subtype (Submodule.ker_subtype P)
  have hspan : Submodule.span K (Set.range v) = P := by
    change Submodule.span K (Set.range (P.subtype ∘ b)) = P
    rw [Set.range_comp, Submodule.span_image, b.span_eq, Submodule.map_subtype_top]
  have hφv : LinearIndependent L (φ ∘ v) :=
    (linearIndependent_algebraMap_comp_iff (R := K) (S := L)).mpr hv
  have hspan_image (s : Set (m → K)) :
      Submodule.span L (φ '' s) = Submodule.span L (↑((Submodule.span K s).map φ) : Set (m → L)) := by
    rw [Submodule.map_span, Submodule.span_span_of_tower K L]
  have hcols : (M.map (algebraMap K L)).col = φ ∘ M.col := rfl
  rw [Matrix.rank_eq_finrank_span_cols, hcols, Set.range_comp, hspan_image]
  change Module.finrank L (Submodule.span L (↑(P.map φ) : Set (m → L))) = M.rank
  rw [← hspan, ← hspan_image, ← Set.range_comp, finrank_span_eq_card hφv, Fintype.card_fin]
  exact (Matrix.rank_eq_finrank_span_cols M).symm

end FreeProductSpecialization
