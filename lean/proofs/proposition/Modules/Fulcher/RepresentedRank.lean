import Target

namespace FreeProductBaseChange

open Module

variable (F K : Type) [Field F] [Field K] [Algebra F K]

noncomputable def extension {n : ℕ} (U : Submodule F (Fin n → F)) :
    Submodule K (Fin n → K) :=
  Submodule.span K (Pi.algebraMap (Fin n) F K '' (U : Set (Fin n → F)))

theorem extension_span {n : ℕ} (s : Set (Fin n → F)) :
    extension F K (Submodule.span F s) =
      Submodule.span K (Pi.algebraMap (Fin n) F K '' s) := by
  change Submodule.span K
    (↑((Submodule.span F s).map (Pi.algebraMap (Fin n) F K)) : Set (Fin n → K)) = _
  rw [Submodule.map_span, Submodule.span_span_of_tower F K]

theorem extension_mono {n : ℕ} {U V : Submodule F (Fin n → F)} (h : U ≤ V) :
    extension F K U ≤ extension F K V :=
  Submodule.span_mono (Set.image_mono h)

theorem extension_sup {n : ℕ} (U V : Submodule F (Fin n → F)) :
    extension F K (U ⊔ V) = extension F K U ⊔ extension F K V := by
  have heq : U ⊔ V = Submodule.span F ((U : Set (Fin n → F)) ∪ (V : Set (Fin n → F))) := by
    rw [Submodule.span_union, Submodule.span_eq, Submodule.span_eq]
  rw [heq, extension_span, Set.image_union, Submodule.span_union]
  rfl

noncomputable def basisMatrix {n : ℕ} (U : Submodule F (Fin n → F)) :
    Matrix (Fin n) (Fin (finrank F U)) K :=
  Matrix.of fun j i => algebraMap F K ((Module.finBasis F U i : Fin n → F) j)

theorem extension_eq_column_span {n : ℕ} (U : Submodule F (Fin n → F)) :
    extension F K U = Submodule.span K (Set.range (basisMatrix F K U).col) := by
  have hb : Submodule.span F (Set.range (U.subtype ∘ Module.finBasis F U)) = U := by
    rw [Set.range_comp, Submodule.span_image, (Module.finBasis F U).span_eq,
      Submodule.map_subtype_top]
  have hm : (basisMatrix F K U).col =
      Pi.algebraMap (Fin n) F K ∘ (U.subtype ∘ Module.finBasis F U) := rfl
  rw [hm, Set.range_comp, ← extension_span, hb]

theorem extension_finrank {n : ℕ} (U : Submodule F (Fin n → F)) :
    finrank K (extension F K U) = finrank F U := by
  rw [extension_eq_column_span]
  have hb : LinearIndependent F (U.subtype ∘ Module.finBasis F U) :=
    (Module.finBasis F U).linearIndependent.map' U.subtype U.ker_subtype
  have h : LinearIndependent K (basisMatrix F K U).col :=
    (linearIndependent_algebraMap_comp_iff (R := F) (S := K)).mpr hb
  rw [finrank_span_eq_card h, Fintype.card_fin]

theorem extension_inf {n : ℕ} (U V : Submodule F (Fin n → F)) :
    extension F K (U ⊓ V) = extension F K U ⊓ extension F K V := by
  have hle : extension F K (U ⊓ V) ≤ extension F K U ⊓ extension F K V :=
    le_inf (extension_mono F K inf_le_left) (extension_mono F K inf_le_right)
  have hF := Submodule.finrank_sup_add_finrank_inf_eq U V
  have hK := Submodule.finrank_sup_add_finrank_inf_eq (extension F K U) (extension F K V)
  rw [← extension_sup F K U V, extension_finrank, extension_finrank, extension_finrank] at hK
  refine Submodule.eq_of_le_of_finrank_le hle ?_
  rw [extension_finrank]
  omega

theorem extension_map {m n : ℕ} (f : (Fin m → F) →ₗ[F] (Fin n → F))
    (g : (Fin m → K) →ₗ[K] (Fin n → K))
    (h : ∀ x : Fin m → F, g (Pi.algebraMap (Fin m) F K x) = Pi.algebraMap (Fin n) F K (f x))
    (U : Submodule F (Fin m → F)) : extension F K (U.map f) = (extension F K U).map g := by
  change Submodule.span K (Pi.algebraMap (Fin n) F K '' (↑(U.map f) : Set _)) =
    (Submodule.span K (Pi.algebraMap (Fin m) F K '' (U : Set _))).map g
  rw [Submodule.map_span]
  congr 1
  change Pi.algebraMap (Fin n) F K '' (f '' (U : Set (Fin m → F))) =
    g '' (Pi.algebraMap (Fin m) F K '' (U : Set (Fin m → F)))
  rw [Set.image_image, Set.image_image]
  exact congrArg (fun q : (Fin m → F) → (Fin n → K) => q '' (U : Set (Fin m → F)))
    (funext h).symm

theorem extension_top (n : ℕ) :
    extension F K (⊤ : Submodule F (Fin n → F)) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [extension_finrank, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun]

theorem extension_ker {m n : ℕ} (f : (Fin m → F) →ₗ[F] (Fin n → F))
    (g : (Fin m → K) →ₗ[K] (Fin n → K))
    (h : ∀ x : Fin m → F, g (Pi.algebraMap (Fin m) F K x) = Pi.algebraMap (Fin n) F K (f x)) :
    extension F K f.ker = g.ker := by
  have hle : extension F K f.ker ≤ g.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    change _ ∈ g.ker
    rw [LinearMap.mem_ker, h, LinearMap.mem_ker.mp hx, map_zero]
  have hr : extension F K f.range = g.range := by
    rw [← Submodule.map_top f, extension_map F K f g h, extension_top, Submodule.map_top]
  have hF := f.finrank_range_add_finrank_ker
  have hK := g.finrank_range_add_finrank_ker
  rw [← hr, extension_finrank] at hK
  rw [Module.finrank_fin_fun] at hF hK
  apply Submodule.eq_of_le_of_finrank_le hle
  rw [extension_finrank]
  omega

def leftProj (m n : ℕ) : (Fin (m + n) → F) →ₗ[F] (Fin m → F) :=
  (LinearMap.fst F (Fin m → F) (Fin n → F)).comp FulcherFreeProduct.splitCoordinates.toLinearMap

def rightProj (m n : ℕ) : (Fin (m + n) → F) →ₗ[F] (Fin n → F) :=
  (LinearMap.snd F (Fin m → F) (Fin n → F)).comp FulcherFreeProduct.splitCoordinates.toLinearMap

theorem leftProj_commutes (m n : ℕ) (x : Fin (m + n) → F) :
    leftProj K m n (Pi.algebraMap (Fin (m + n)) F K x) =
      Pi.algebraMap (Fin m) F K (leftProj F m n x) := by
  ext i
  rfl

theorem rightProj_commutes (m n : ℕ) (x : Fin (m + n) → F) :
    rightProj K m n (Pi.algebraMap (Fin (m + n)) F K x) =
      Pi.algebraMap (Fin n) F K (rightProj F m n x) := by
  ext i
  rfl

theorem represented_rank_eq {n r : ℕ} (G : Matrix (Fin r) (Fin n) K)
    (U : Submodule F (Fin n → F)) :
    FulcherFreeProduct.representedRank G U = finrank K ((extension F K U).map G.mulVecLin) := by
  change (G * basisMatrix F K U).rank = _
  have hcol : (G * basisMatrix F K U).col = G.mulVecLin ∘ (basisMatrix F K U).col := rfl
  rw [Matrix.rank_eq_finrank_span_cols, hcol, Set.range_comp, Submodule.span_image,
    extension_eq_column_span]

theorem represented_full_rank_iff_injective {n r : ℕ} (G : Matrix (Fin r) (Fin n) K)
    (U : Submodule F (Fin n → F)) :
    FulcherFreeProduct.representedRank G U = finrank F U ↔
      Function.Injective (G.mulVecLin.domRestrict (extension F K U)) := by
  let f := G.mulVecLin.domRestrict (extension F K U)
  have hdim := f.finrank_range_add_finrank_ker
  rw [extension_finrank F K U] at hdim
  have he : f.range = (extension F K U).map G.mulVecLin := by
    rw [LinearMap.range_domRestrict]
  rw [represented_rank_eq F K, ← he, ← LinearMap.ker_eq_bot]
  constructor
  · intro h
    have hz : finrank K f.ker = 0 := by omega
    exact Submodule.finrank_eq_zero.mp hz
  · intro h
    change f.ker = ⊥ at h
    rw [h, finrank_bot, add_zero] at hdim
    exact hdim

theorem represented_rank_axioms {n r : ℕ} (G : Matrix (Fin r) (Fin n) K) :
    FulcherFreeProduct.IsQMatroidRank (FulcherFreeProduct.representedRank (F := F) G) := by
  refine ⟨?_, ?_, ?_⟩
  · intro U
    rw [represented_rank_eq F K, ← extension_finrank F K U]
    exact Submodule.finrank_map_le G.mulVecLin (extension F K U)
  · intro U V hUV
    rw [represented_rank_eq F K, represented_rank_eq F K]
    exact Submodule.finrank_mono (Submodule.map_mono (extension_mono F K hUV))
  · intro U V
    simp only [represented_rank_eq F K]
    rw [extension_sup F K U V, Submodule.map_sup]
    let A := (extension F K U).map G.mulVecLin
    let B := (extension F K V).map G.mulVecLin
    have h : (extension F K (U ⊓ V)).map G.mulVecLin ≤ A ⊓ B :=
      le_inf (Submodule.map_mono (extension_mono F K inf_le_left))
        (Submodule.map_mono (extension_mono F K inf_le_right))
    exact (Nat.add_le_add_left (Submodule.finrank_mono h) _).trans_eq
      (Submodule.finrank_sup_add_finrank_inf_eq A B)

end FreeProductBaseChange
