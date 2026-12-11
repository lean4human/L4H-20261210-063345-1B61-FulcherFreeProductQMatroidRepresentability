import Fulcher.Specialization

namespace FreeProductAffine

open Matrix MvPolynomial

variable {K σ : Type} [Field K] [Fintype σ]
variable {a b : ℕ}

noncomputable def family (M : Matrix (Fin a) (Fin b) K)
    (D : σ → Matrix (Fin a) (Fin b) K) (x : σ → K) :
    Matrix (Fin a) (Fin b) K :=
  M + ∑ i, x i • D i

noncomputable def polynomialFamily (M : Matrix (Fin a) (Fin b) K)
    (D : σ → Matrix (Fin a) (Fin b) K) :
    Matrix (Fin a) (Fin b) (MvPolynomial σ K) :=
  Matrix.of fun j k => C (M j k) + ∑ i, X i * C (D i j k)

theorem polynomial_eval (M : Matrix (Fin a) (Fin b) K)
    (D : σ → Matrix (Fin a) (Fin b) K) (x : σ → K) :
    (polynomialFamily M D).map (eval x) = family M D x := by
  ext j k
  simp [polynomialFamily, family, Matrix.sum_apply]

theorem exists_common_injective {ι : Type} [Fintype ι] [Infinite K]
    (M : Matrix (Fin a) (Fin b) K) (D : σ → Matrix (Fin a) (Fin b) K)
    (d : ι → ℕ) (B : ∀ i, Matrix (Fin b) (Fin (d i)) K)
    (h : ∀ i, ∃ x, Function.Injective ((family M D x * B i).mulVecLin)) :
    ∃ x, ∀ i, Function.Injective ((family M D x * B i).mulVecLin) := by
  classical
  choose x hx using h
  have hleft (i : ι) : ∃ L : Matrix (Fin (d i)) (Fin a) K,
      L * (family M D (x i) * B i) = 1 := by
    let N := family M D (x i) * B i
    obtain ⟨f, hf⟩ := N.mulVecLin.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr (hx i))
    refine ⟨LinearMap.toMatrix' f, ?_⟩
    simpa [LinearMap.toMatrix'_comp, ← Matrix.toLin'_apply'] using
      congrArg (fun f : (Fin (d i) → K) →ₗ[K] (Fin (d i) → K) => LinearMap.toMatrix' f) hf
  choose L hL using hleft
  let P := polynomialFamily M D
  let c : K →+* MvPolynomial σ K := MvPolynomial.C
  let Δ (i : ι) : MvPolynomial σ K := ((L i).map c * (P * (B i).map c)).det
  have heval (y : σ → K) (i : ι) :
      eval y (Δ i) = (L i * (family M D y * B i)).det := by
    change eval y (((L i).map c * (P * (B i).map c)).det) = _
    rw [RingHom.map_det]
    change (((L i).map c * (P * (B i).map c)).map (eval y)).det = _
    have hcoeff {u v : Type} (T : Matrix u v K) : (T.map c).map (eval y) = T := by
      ext j k
      simp [c]
    rw [Matrix.map_mul, Matrix.map_mul, hcoeff, hcoeff, polynomial_eval M D]
  have hne (i : ι) : Δ i ≠ 0 := by
    intro hi
    have hh := heval (x i) i
    rw [hi, map_zero, hL i, Matrix.det_one] at hh
    exact zero_ne_one hh
  obtain ⟨y, hy⟩ := FreeProductSpecialization.exists_common_nonzero Δ hne
  refine ⟨y, fun i => ?_⟩
  have hd := hy i
  rw [heval] at hd
  have hinj := Matrix.mulVec_injective_of_det_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hd)
  intro u v huv
  apply hinj
  change (L i * (family M D y * B i)).mulVecLin u =
    (L i * (family M D y * B i)).mulVecLin v
  rw [Matrix.mulVecLin_mul]
  exact congrArg (L i).mulVecLin huv

end FreeProductAffine
