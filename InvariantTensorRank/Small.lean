module

public import InvariantTensorRank.Short

@[expose] public section
noncomputable section
namespace InvariantTensorRank
open Tensor Word Requests
open scoped Classical

universe u
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
variable {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
variable (p : ∀ i, Sym (I i) n)

def layerSize (I : ι → Type) [∀ i, Fintype (I i)] (j : ℕ) : ℕ :=
  ((∑ i, 4 * Fintype.card (I i)) * j + 1) ^ Fintype.card (∀ i, I i)

def smallSet (E : Type*) [Field E] (j : ℕ) :=
  {x : (∀ i, Content (p i)) → E | contentInvariant p x ∧ asymptoticRank x < 2^j}

variable [∀ i, Nonempty (I i)]

theorem small_dimension (E : Type*) [Field E] [CharZero E] (j : ℕ) :
    Module.finrank E (Submodule.span E (smallSet p E j)) ≤ layerSize I j := by
  let z := fun i => Classical.arbitrary (I i)
  let u := ∑ i, 4 * Fintype.card (I i) * j
  let T := {m | eligible p z u m}
  let _ : Fintype T := (finite_eligible p z u).fintype
  let D := fun m : T => diagram p z E m.val
  have hsub : Submodule.span E (smallSet p E j) ≤ Submodule.span E (Set.range D) := by
    apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨s,c,hs,hx⟩ := expansion p z hx.1 hx.2
    rw [hx]
    exact Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨⟨m,(hs m hm).1⟩,rfl⟩)
  refine (Submodule.finrank_mono hsub).trans ((finrank_range_le_card D).trans ?_)
  have h (m : T) (a : ∀ i, I i) : m.val a ≤ u :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)).trans m.property.1
  let f := fun (m : T) a => (⟨_,Nat.lt_succ_of_le (h m a)⟩ : Fin (u+1))
  have hi : Function.Injective f := fun _ _ he =>
    Subtype.ext (funext fun a => congrArg Fin.val (congrFun he a))
  simpa only [Fintype.card_fun,Fintype.card_fin,layerSize,Finset.sum_mul,u]
    using Fintype.card_le_of_injective f hi

omit [∀ i, Nonempty (I i)] in
theorem small_specialize (E : Type*) [Field E] [CharZero E] [IsAlgClosed E]
    {r j : ℕ} (t : Fin r → (∀ i, Content (p i))) (A : Fin r → (∀ i, Content (p i)) → ℚ)
    (h : ∀ y ∈ smallSet p E j, ∀ b, y b = ∑ a, y (t a) * algebraMap ℚ E (A a b))
    (K : Type*) [Field K] [CharZero K] (x : (∀ i, Content (p i)) → K)
    (hx : x ∈ smallSet p K j) (b : ∀ i, Content (p i)) :
    x b = ∑ a, x (t a) * algebraMap ℚ K (A a b) := by
  by_contra hne
  let d := x b - ∑ a, x (t a) * algebraMap ℚ K (A a b)
  have hd : d ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨R,y,hR,hc,hy,hφ⟩ := sublevel_subalgebra (E := E)
    (I := fun i => Content (p i)) id x (z := 2^j) hx.2 d⁻¹
  obtain ⟨φ⟩ := specialize E R
  let c : R := ⟨d⁻¹,hc⟩
  have he : (y b - ∑ a, y (t a) * algebraMap ℚ R (A a b)) * c = 1 := by
    apply (show Function.Injective R.val from Subtype.val_injective)
    simp only [map_mul, map_sub, map_sum, map_one]
    change ((y b).val - ∑ a, (y (t a)).val * algebraMap ℚ K (A a b)) * d⁻¹ = 1
    simp only [hy]
    exact mul_inv_cancel₀ hd
  have he' := congrArg φ he
  have hs : contentInvariant p (φ ∘ y) := by
    intro σ w
    exact congrArg φ (Subtype.ext ((hy _).trans ((hx.1 σ w).trans (hy w).symm)))
  have hm := h _ ⟨hs,hφ φ⟩ b
  simp only [Function.comp_apply] at hm
  simp only [map_mul, map_sub, map_sum, AlgHom.commutes, map_one, hm, sub_self, zero_mul] at he'
  exact zero_ne_one he'

theorem small_rows (j : ℕ) :
    ∃ (r : ℕ) (t : Fin r → (∀ i, Content (p i))) (A : Fin r → (∀ i, Content (p i)) → ℚ),
      r ≤ layerSize I j ∧
      (∀ a, contentInvariant p (A a) ∧ asymptoticRank (A a) ≤ layerSize I j * (2:ℝ)^j) ∧
      ∀ (K : Type u) [Field K] [CharZero K] (x : (∀ i, Content (p i)) → K),
        x ∈ smallSet p K j → ∀ b, x b = ∑ a, x (t a) * algebraMap ℚ K (A a b) := by
  let E := AlgebraicClosure ℚ
  let S := smallSet p E j
  have hs : ∀ (σ : E ≃ₐ[ℚ] E), ∀ x ∈ S, σ ∘ x ∈ S := fun σ x hx =>
    ⟨fun τ w => congrArg σ (hx.1 τ w),(asymptotic_extend σ.toAlgHom.toRingHom x).trans_lt hx.2⟩
  obtain ⟨r,t,A,hr,hA,he⟩ := fixed_rows (S := S) hs
  have hd := small_dimension p E j
  refine ⟨r,t,A,hr.trans hd,fun a => ⟨?_,?_⟩,small_specialize p E t A
    (fun y hy => he y (Submodule.subset_span hy))⟩
  · have h : ∀ y ∈ Submodule.span E S, contentInvariant p y := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem x hx => exact hx.1
      | zero => exact fun _ _ => rfl
      | add x y _ _ h g => exact fun σ w => congrArg₂ (· + ·) (h σ w) (g σ w)
      | smul c x _ h => exact fun σ w => congrArg (c * ·) (h σ w)
    exact fun σ w => (algebraMap ℚ E).injective (h _ (hA a) σ w)
  · rw [← asymptotic_algebraic (E := E)]
    have hz : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
    exact (asymptotic_span (S := S) LinearMap.id hz (fun _ hx => hx.2) (hA a)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) (by positivity))

end InvariantTensorRank
