import Fulcher.LocalCriterion
import Fulcher.AffineFamily

namespace FreeProductCommonBlock

open Module FreeProductBaseChange FreeProductCriterion

private theorem matrix_injective_iff_full_rank {K : Type} [Field K] {a b : ℕ}
    (M : Matrix (Fin a) (Fin b) K) :
    Function.Injective M.mulVecLin ↔ M.rank = b := by
  have h := M.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun] at h
  change M.rank + finrank K M.mulVecLin.ker = b at h
  rw [← LinearMap.ker_eq_bot]
  constructor
  · intro hk
    rw [hk, finrank_bot, add_zero] at h
    exact h
  · intro hr
    exact Submodule.finrank_eq_zero.mp (by omega)

theorem exists_common_block_matrix {F K : Type} [Field F] [Fintype F] [Field K]
    [Algebra F K] [Infinite K] {m n r s : ℕ}
    (G : Matrix (Fin r) (Fin m) K) (H : Matrix (Fin s) (Fin n) K) :
    ∃ (t : ℕ) (M : Matrix (Fin t) (Fin (m + n)) K),
      ∀ X : Submodule F (Fin (m + n) → F),
      FulcherFreeProduct.representedRank M X = finrank F X ↔
        FulcherFreeProduct.IsFreeProductIndependent
          (FulcherFreeProduct.representedRank G) (FulcherFreeProduct.representedRank H) X := by
  classical
  let W := G.mulVecLin.range × (Fin s → K)
  let t := finrank K W
  let E := (Module.finBasis K W).equivFun
  let V := (Fin n → K) →ₗ[K] G.mulVecLin.range
  let T := Matrix (Fin t) (Fin (m + n)) K
  let rep (h : V) : T := LinearMap.toMatrix' (E.toLinearMap.comp (blockMap G H h))
  let variations : V →ₗ[K] T :=
    { toFun := fun h => LinearMap.toMatrix'
        (E.toLinearMap.comp ((h.comp (rightProj K m n)).prod 0))
      map_add' := by
        intro f g
        ext i j
        let z := rightProj K m n (Pi.single j 1)
        change E (f z + g z, 0) i = E (f z, 0) i + E (g z, 0) i
        have h : (f z, (0 : Fin s → K)) + (g z, 0) = (f z + g z, 0) :=
          Prod.ext rfl (add_zero _)
        have he := E.map_add (f z, 0) (g z, 0)
        rw [h] at he
        exact congrFun he i
      map_smul' := by
        intro c f
        ext i j
        let z := rightProj K m n (Pi.single j 1)
        change E (c • f z, 0) i = c • E (f z, 0) i
        have h : c • (f z, (0 : Fin s → K)) = (c • f z, 0) :=
          Prod.ext rfl (smul_zero _)
        have he := E.map_smul c (f z, 0)
        rw [h] at he
        exact congrFun he i }
  have hrep (h : V) : rep h = rep 0 + variations h := by
    ext i j
    let z : Fin (m + n) → K := Pi.single j 1
    let a := G.mulVecLin.rangeRestrict (leftProj K m n z)
    let c := h (rightProj K m n z)
    let d := H.mulVecLin (rightProj K m n z)
    change E (a + c, d) i = E (a + (0 : V) (rightProj K m n z), d) i + E (c, 0) i
    rw [LinearMap.zero_apply, add_zero]
    have hadd : (a, d) + (c, (0 : Fin s → K)) = (a + c, d) :=
      Prod.ext rfl (add_zero _)
    have he := E.map_add (a, d) (c, 0)
    rw [hadd] at he
    exact congrFun he i
  let b := Module.finBasis K V
  let D i := variations (b i)
  have hf (x : Fin (finrank K V) → K) :
      FreeProductAffine.family (rep 0) D x = rep (b.equivFun.symm x) := by
    rw [FreeProductAffine.family, hrep (b.equivFun.symm x),
      Module.Basis.equivFun_symm_apply, map_sum]
    simp only [D, map_smul]
  have hequiv (h : V) (X : Submodule F (Fin (m + n) → F)) :
      Function.Injective (((rep h) * basisMatrix F K X).mulVecLin) ↔
        Function.Injective ((blockMap G H h).domRestrict (extension F K X)) := by
    rw [matrix_injective_iff_full_rank]
    change FulcherFreeProduct.representedRank (rep h) X = finrank F X ↔ _
    rw [represented_full_rank_iff_injective F K]
    have he : (rep h).mulVecLin = E.toLinearMap.comp (blockMap G H h) := by
      change Matrix.toLin' (LinearMap.toMatrix' _) = _
      exact Matrix.toLin'_toMatrix' _
    rw [he]
    constructor
    · intro hh x y hxy
      apply hh
      exact congrArg E hxy
    · intro hh x y hxy
      apply hh
      exact E.injective hxy
  let Good := {X : Submodule F (Fin (m + n) → F) //
    FulcherFreeProduct.IsFreeProductIndependent
      (FulcherFreeProduct.representedRank G) (FulcherFreeProduct.representedRank H) X}
  let _ : Fintype Good := Fintype.ofFinite _
  have hlocal (X : Good) : ∃ x, Function.Injective
      (((FreeProductAffine.family (rep 0) D x) * basisMatrix F K X.val).mulVecLin) := by
    obtain ⟨h, hh⟩ := (block_criterion G H X.val).mpr X.property
    refine ⟨b.equivFun h, ?_⟩
    rw [hf, LinearEquiv.symm_apply_apply]
    exact (hequiv h X.val).mpr hh
  obtain ⟨x, hx⟩ := FreeProductAffine.exists_common_injective (rep 0) D
    (fun X : Good => finrank F X.val) (fun X => basisMatrix F K X.val) hlocal
  let h := b.equivFun.symm x
  refine ⟨t, rep h, fun X => ?_⟩
  change (rep h * basisMatrix F K X).rank = finrank F X ↔ _
  rw [← matrix_injective_iff_full_rank, hequiv]
  constructor
  · intro hinj
    exact (block_criterion G H X).mp ⟨h, hinj⟩
  · intro hGood
    have hh := hx (⟨X, hGood⟩ : Good)
    rw [hf] at hh
    exact (hequiv h X).mp hh

end FreeProductCommonBlock
