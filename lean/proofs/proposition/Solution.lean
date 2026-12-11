import Target
import Fulcher.CommonBlock

open Module FreeProductBaseChange FreeProductSpecialization

private theorem representedRank_map_of_algHom {F K L : Type} [Field F] [Field K] [Field L]
    [Algebra F K] [Algebra F L] {n r : ℕ} (φ : K →ₐ[F] L)
    (G : Matrix (Fin r) (Fin n) K) (U : Submodule F (Fin n → F)) :
    FulcherFreeProduct.representedRank (G.map φ) U = FulcherFreeProduct.representedRank G U := by
  let : Algebra K L := φ.toRingHom.toAlgebra
  have hB : (basisMatrix F K U).map φ = basisMatrix F L U := by
    ext i j
    exact φ.commutes _
  change (G.map φ * basisMatrix F L U).rank = (G * basisMatrix F K U).rank
  rw [← hB, ← Matrix.map_mul]
  exact rank_map_algebraMap (G * basisMatrix F K U)

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro F instF instFinite m n ρ₁ ρ₂ _ _ h₁ h₂
  obtain ⟨K₁, f₁, a₁, d₁, r, G, hG⟩ := h₁
  obtain ⟨K₂, f₂, a₂, d₂, s, H, hH⟩ := h₂
  let : Field K₁ := f₁
  let : Field K₂ := f₂
  let : Algebra F K₁ := a₁
  let : Algebra F K₂ := a₂
  let : FiniteDimensional F K₁ := d₁
  let : FiniteDimensional F K₂ := d₂
  let L := AlgebraicClosure F
  let φ₁ : K₁ →ₐ[F] L := IsAlgClosed.lift
  let φ₂ : K₂ →ₐ[F] L := IsAlgClosed.lift
  let G' := G.map φ₁
  let H' := H.map φ₂
  have hρ₁ : FulcherFreeProduct.representedRank (F := F) G' = ρ₁ := by
    funext U
    exact (representedRank_map_of_algHom φ₁ G U).trans (hG U)
  have hρ₂ : FulcherFreeProduct.representedRank (F := F) H' = ρ₂ := by
    funext U
    exact (representedRank_map_of_algHom φ₂ H U).trans (hH U)
  obtain ⟨t, M, hM⟩ :=
    FreeProductCommonBlock.exists_common_block_matrix (F := F) G' H'
  obtain ⟨E, hdim, hmem⟩ :=
    finite_field_of_entries (K := F) (L := L) (fun ij : Fin t × Fin (m + n) => M ij.1 ij.2)
  let N : Matrix (Fin t) (Fin (m + n)) E :=
    Matrix.of fun i j => ⟨M i j, hmem (i, j)⟩
  have hNM : N.map E.val = M := rfl
  let ρ := FulcherFreeProduct.representedRank (F := F) N
  refine ⟨ρ, represented_rank_axioms F E N, ⟨E, inferInstance, inferInstance, hdim, t, N, ?_⟩, ?_⟩
  · intro U
    rfl
  · intro X
    have hpres := representedRank_map_of_algHom E.val N X
    rw [hNM] at hpres
    change FulcherFreeProduct.representedRank N X = finrank F X ↔ _
    rw [← hpres, hM X, hρ₁, hρ₂]
