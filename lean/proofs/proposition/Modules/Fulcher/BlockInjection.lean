import Mathlib

namespace FreeProductBlock

open LinearMap Module

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K V] [FiniteDimensional K W]

private theorem exists_injective_of_finrank_le (h : finrank K V ≤ finrank K W) :
    ∃ f : V →ₗ[K] W, Function.Injective f := by
  let eV := (Module.finBasis K V).equivFun
  let eW := (Module.finBasis K W).equivFun
  let pad : (Fin (finrank K V) → K) →ₗ[K] (Fin (finrank K W) → K) :=
    { toFun := fun u i => if hi : i.val < finrank K V then u ⟨i.val, hi⟩ else 0
      map_add' := by
        intro u v
        funext i
        by_cases hi : i.val < finrank K V <;> simp [hi]
      map_smul' := by
        intro r u
        funext i
        by_cases hi : i.val < finrank K V <;> simp [hi] }
  have hpad : Function.Injective pad := by
    intro u v huv
    funext i
    simpa [pad, i.isLt] using congrFun huv (Fin.castLE h i)
  exact ⟨eW.symm.toLinearMap.comp (pad.comp eV.toLinearMap),
    eW.symm.injective.comp (hpad.comp eV.injective)⟩

/-- An injective map on a subspace extends injectively if the ambient dimensions allow it. -/
theorem exists_injective_extension {S : Submodule K V} (f : S →ₗ[K] W)
    (hf : Function.Injective f) (h : finrank K V ≤ finrank K W) :
    ∃ F : V →ₗ[K] W, Function.Injective F ∧ F.comp S.subtype = f := by
  obtain ⟨i, hi⟩ := exists_injective_of_finrank_le h
  let j := i.comp S.subtype
  have hj : Function.Injective j := hi.comp Subtype.val_injective
  let ej := LinearEquiv.ofInjective j hj
  let ef := LinearEquiv.ofInjective f hf
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq (ej.symm.trans ef)
  refine ⟨g.toLinearMap.comp i, g.injective.comp hi, ?_⟩
  ext x
  have heq := hg (ej x)
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] at heq
  exact heq.symm

variable {Y Z : Type} [AddCommGroup Y] [Module K Y] [AddCommGroup Z] [Module K Z]

/-- A free upper-right block gives an injection exactly when the two forced restrictions allow it. -/
theorem exists_injective_block (a : V →ₗ[K] W) (p : V →ₗ[K] Y) (b : Y →ₗ[K] Z) :
    (∃ h : Y →ₗ[K] W, Function.Injective ((a + h.comp p).prod (b.comp p))) ↔
      Function.Injective (a.domRestrict p.ker) ∧ finrank K (b.comp p).ker ≤ finrank K W := by
  constructor
  · rintro ⟨h, hh⟩
    constructor
    · intro x y hxy
      apply Subtype.ext
      apply hh
      have hx : p x = 0 := LinearMap.mem_ker.mp x.property
      have hy : p y = 0 := LinearMap.mem_ker.mp y.property
      have ha : a x = a y := hxy
      change (a x + h (p x), b (p x)) = (a y + h (p y), b (p y))
      simp [hx, hy, ha]
    · have hInj : Function.Injective ((a + h.comp p).domRestrict (b.comp p).ker) := by
        intro x y hxy
        apply Subtype.ext
        apply hh
        apply Prod.ext hxy
        change (b.comp p) x = (b.comp p) y
        rw [LinearMap.mem_ker.mp x.property, LinearMap.mem_ker.mp y.property]
      exact LinearMap.finrank_le_finrank_of_injective hInj
  · rintro ⟨ha, hdim⟩
    let T := (b.comp p).ker
    let pT := p.domRestrict T
    let aT := a.domRestrict T
    have hinj : Function.Injective (aT.domRestrict pT.ker) := by
      intro x y hxy
      let x' : p.ker := ⟨x.val.val, LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp x.property)⟩
      let y' : p.ker := ⟨y.val.val, LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp y.property)⟩
      have he : x' = y' := ha hxy
      have hv : (x.val : V) = (y.val : V) := congrArg (fun z : p.ker => (z : V)) he
      exact Subtype.ext (Subtype.ext hv)
    obtain ⟨j, hj, hrest⟩ := exists_injective_extension (aT.domRestrict pT.ker) hinj hdim
    let d := j - aT
    have hker : pT.ker ≤ d.ker := by
      intro x hx
      have h := LinearMap.congr_fun hrest ⟨x, hx⟩
      exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr h)
    let u : pT.range →ₗ[K] W := (pT.ker.liftQ d hker).comp pT.quotKerEquivRange.symm.toLinearMap
    obtain ⟨h, hh⟩ := u.exists_extend
    have hfactor (x : T) : h (pT x) = d x := by
      let y : pT.range := ⟨pT x, LinearMap.mem_range_self pT x⟩
      have he := LinearMap.congr_fun hh y
      change h (pT x) = (pT.ker.liftQ d hker) (pT.quotKerEquivRange.symm y) at he
      rw [pT.quotKerEquivRange_symm_apply_image] at he
      exact he
    refine ⟨h, LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)⟩
    intro x hx
    have hx₁ : a x + h (p x) = 0 := congrArg Prod.fst hx
    have hx₂ : (b.comp p) x = 0 := congrArg Prod.snd hx
    let x' : T := ⟨x, LinearMap.mem_ker.mpr hx₂⟩
    have hhx : h (p x) = j x' - a x := hfactor x'
    have hjx : j x' = 0 := by
      rw [hhx, add_sub_cancel] at hx₁
      exact hx₁
    exact congrArg Subtype.val (hj (hjx.trans (j.map_zero).symm))

end FreeProductBlock
