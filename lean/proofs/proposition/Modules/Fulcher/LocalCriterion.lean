import Fulcher.RepresentedRank
import Fulcher.BlockInjection

namespace FreeProductCriterion

open Module FreeProductBaseChange

variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {m n : ℕ}

noncomputable def leftPart (X : Submodule F (Fin (m + n) → F)) :
    Submodule F (Fin m → F) :=
  (X ⊓ (rightProj F m n).ker).map (leftProj F m n)

noncomputable def rightPart (X : Submodule F (Fin (m + n) → F)) :
    Submodule F (Fin n → F) :=
  X.map (rightProj F m n)

theorem right_range (X : Submodule F (Fin (m + n) → F)) :
    ((rightProj K m n).domRestrict (extension F K X)).range =
      extension F K (rightPart X) := by
  rw [LinearMap.range_domRestrict, rightPart, extension_map F K _ _ (rightProj_commutes F K m n)]

noncomputable def onLeftKernel (X : Submodule F (Fin (m + n) → F)) :
    ((rightProj K m n).domRestrict (extension F K X)).ker →ₗ[K] (Fin m → K) :=
  ((leftProj K m n).domRestrict (extension F K X)).domRestrict
    ((rightProj K m n).domRestrict (extension F K X)).ker

theorem onLeftKernel_injective (X : Submodule F (Fin (m + n) → F)) :
    Function.Injective (onLeftKernel (K := K) X) := by
  intro x y h
  apply Subtype.ext
  apply Subtype.ext
  apply (FulcherFreeProduct.splitCoordinates (F := K) (m := m) (n := n)).injective
  apply Prod.ext h
  have hx := LinearMap.mem_ker.mp x.property
  have hy := LinearMap.mem_ker.mp y.property
  exact hx.trans hy.symm

theorem left_range (X : Submodule F (Fin (m + n) → F)) :
    (onLeftKernel (K := K) X).range = extension F K (leftPart X) := by
  let U := extension F K X
  let p := (rightProj K m n).domRestrict U
  have he : p.ker.map U.subtype = U ⊓ (rightProj K m n).ker := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, hy⟩
    · rintro ⟨hx, hker⟩
      exact ⟨⟨x, hx⟩, hker, rfl⟩
  rw [leftPart, extension_map F K _ _ (leftProj_commutes F K m n), extension_inf,
    extension_ker F K _ _ (rightProj_commutes F K m n)]
  change ((leftProj K m n).domRestrict U |>.domRestrict p.ker).range =
    (U ⊓ (rightProj K m n).ker).map (leftProj K m n)
  rw [LinearMap.range_domRestrict, ← he, ← Submodule.map_comp]
  rfl

noncomputable def leftEquiv (X : Submodule F (Fin (m + n) → F)) :
    ((rightProj K m n).domRestrict (extension F K X)).ker ≃ₗ[K]
      extension F K (leftPart X) :=
  (LinearEquiv.ofInjective (onLeftKernel (K := K) X) (onLeftKernel_injective X)).trans
    (LinearEquiv.ofEq _ _ (left_range X))

theorem left_ker_finrank (X : Submodule F (Fin (m + n) → F)) :
    finrank K ((rightProj K m n).domRestrict (extension F K X)).ker =
      finrank F (leftPart X) := by
  rw [(leftEquiv (K := K) X).finrank_eq, extension_finrank]

noncomputable def blockMap {r s : ℕ}
    (G : Matrix (Fin r) (Fin m) K) (H : Matrix (Fin s) (Fin n) K)
    (h : (Fin n → K) →ₗ[K] G.mulVecLin.range) :
    (Fin (m + n) → K) →ₗ[K] (G.mulVecLin.range × (Fin s → K)) :=
  (G.mulVecLin.rangeRestrict.comp (leftProj K m n) + h.comp (rightProj K m n)).prod
    (H.mulVecLin.comp (rightProj K m n))

theorem block_criterion {r s : ℕ}
    (G : Matrix (Fin r) (Fin m) K) (H : Matrix (Fin s) (Fin n) K)
    (X : Submodule F (Fin (m + n) → F)) :
    (∃ h, Function.Injective ((blockMap G H h).domRestrict (extension F K X))) ↔
      FulcherFreeProduct.IsFreeProductIndependent
        (FulcherFreeProduct.representedRank G) (FulcherFreeProduct.representedRank H) X := by
  let A := G.mulVecLin
  let B := H.mulVecLin
  let U := extension F K X
  let p := (rightProj K m n).domRestrict U
  let a := A.rangeRestrict.comp ((leftProj K m n).domRestrict U)
  let E := leftEquiv (K := K) X
  change (∃ h : (Fin n → K) →ₗ[K] A.range,
    Function.Injective ((a + h.comp p).prod (B.comp p))) ↔ _
  rw [FreeProductBlock.exists_injective_block]
  have hleft : Function.Injective (a.domRestrict p.ker) ↔
      FulcherFreeProduct.representedRank G (leftPart X) = finrank F (leftPart X) := by
    rw [represented_full_rank_iff_injective F K]
    constructor
    · intro h x y hxy
      obtain ⟨x', rfl⟩ := E.surjective x
      obtain ⟨y', rfl⟩ := E.surjective y
      apply congrArg E
      apply h
      exact Subtype.ext hxy
    · intro h x y hxy
      apply E.injective
      apply h
      exact congrArg Subtype.val hxy
  rw [hleft]
  have hr1 : finrank K A.range =
      FulcherFreeProduct.representedRank (F := F) G ⊤ := by
    rw [represented_rank_eq F K, extension_top, Submodule.map_top]
  have hr2 : finrank K (B.comp p).range =
      FulcherFreeProduct.representedRank H (rightPart X) := by
    rw [LinearMap.range_comp, right_range, represented_rank_eq F K]
  have hp := p.finrank_range_add_finrank_ker
  have hBp := (B.comp p).finrank_range_add_finrank_ker
  rw [hr2] at hBp
  rw [right_range, extension_finrank F K, left_ker_finrank (K := K) X] at hp
  have hbound2 :=
    (represented_rank_axioms F K H).1 (rightPart X)
  have hbound1 :=
    (represented_rank_axioms F K G).2.1 (leftPart X) ⊤ le_top
  rw [hr1]
  change _ ↔
    FulcherFreeProduct.representedRank G (leftPart X) = finrank F (leftPart X) ∧
      finrank F (rightPart X) - FulcherFreeProduct.representedRank H (rightPart X) ≤
        FulcherFreeProduct.representedRank G ⊤ - FulcherFreeProduct.representedRank G (leftPart X)
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, ?_⟩ <;> omega

end FreeProductCriterion
