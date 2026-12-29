module

public import InvariantTensorRank.Pinned
public import Mathlib.Combinatorics.Pigeonhole

@[expose] public section
noncomputable section
namespace InvariantTensorRank
namespace Word
open Equiv

variable {A K : Type*} [Field K] {n r l : ℕ} {p : Sym A n}

theorem toggle {a b c : Fin r → Fin n}
    (hb : Function.Injective b) (hc : Function.Injective c)
    (hab : ∀ i j, a i ≠ b j) (hac : ∀ i j, a i ≠ c j) (hbc : ∀ i j, b i ≠ c j) :
    ∃ σ : (Fin r → Bool) → Perm (Fin n), ∀ u v : Fin r → Bool, ∀ i : Fin r,
      (σ u * (σ v)⁻¹) (a i) = a i ∧ (u i ≠ v i → (σ u * (σ v)⁻¹) (b i) = c i) := by
  classical
  let e := fun t : Fin r × Bool => if t.2 then c t.1 else b t.1
  have hi : Function.Injective e := by
    rintro ⟨i,s⟩ ⟨j,t⟩
    cases s <;> cases t <;> simp [e,hb.eq_iff,hc.eq_iff,hbc,fun i j => (hbc j i).symm]
  let f := ofInjective e hi
  let g := fun (u : Fin r → Bool) (t : Fin r × Bool) => (t.1,t.2 ^^ u t.1)
  have hg (u : Fin r → Bool) : Function.Involutive (g u) := by
    rintro ⟨i,t⟩
    simp [g]
  let τ : (Fin r → Bool) → Perm (Fin r × Bool) := fun u => (⟨g u,g u,hg u,hg u⟩ : Perm (Fin r × Bool))
  let σ : (Fin r → Bool) → Perm (Fin n) := fun u => (τ u).extendDomain f
  have he (u : Fin r → Bool) (i : Fin r) (s : Bool) :
      σ u (e (i,s)) = e (i,s ^^ u i) :=
    (τ u).extendDomain_apply_image f (i,s)
  have hfix (u : Fin r → Bool) (i : Fin r) : σ u (a i) = a i := by
    apply Perm.extendDomain_apply_not_subtype
    rintro ⟨⟨j,t⟩,h⟩
    cases t
    · exact hab i j h.symm
    · exact hac i j h.symm
  refine ⟨σ,fun u v i => ⟨?_,fun h => ?_⟩⟩
  · have h : (σ v)⁻¹ (a i) = a i := (σ v).injective
      (((σ v).apply_symm_apply _).trans (hfix v i).symm)
    rw [Perm.mul_apply,h,hfix]
  have hv : (σ v)⁻¹ (b i) = e (i,v i) := by
    apply (σ v).injective
    rw [he,Bool.xor_self]
    exact (σ v).apply_symm_apply _
  have huv : (v i ^^ u i) = true := by
    revert h
    cases u i <;> cases v i <;> simp
  rw [Perm.mul_apply,hv,he,huv]
  rfl

theorem diagonal {W : Submodule K (Content p → K)} (hs : stable W)
    {w : Content p → K} (hw : w ∈ W) (x : Content p) (hx : w x ≠ 0)
    {a b c : Fin r → Fin n} (hb : Function.Injective b) (hc : Function.Injective c)
    (hab : ∀ i j, a i ≠ b j) (hac : ∀ i j, a i ≠ c j) (hbc : ∀ i j, b i ≠ c j)
    (hx' : ∀ i, x.val (a i) = x.val (c i))
    (hz : ∀ y : Content p, ∀ j, y.val (a j) = y.val (b j) → w y = 0)
    [Fintype (Content p)] : 2^r ≤ Module.finrank K W := by
  obtain ⟨σ,hσ⟩ := toggle hb hc hab hac hbc
  let f := fun u => act p (σ u) x
  let v := fun u => (w x)⁻¹ • (w ∘ act p (σ u)⁻¹)
  have hv : ∀ u, v u ∈ W := fun u => W.smul_mem _ (hs _ hw _)
  have he (u z : Fin r → Bool) : v u (f z) = if z = u then 1 else 0 := by
    simp only [v,f,Pi.smul_apply,smul_eq_mul,Function.comp_apply,← act_mul]
    split_ifs with e
    · subst z
      rw [mul_inv_cancel]
      exact inv_mul_cancel₀ hx
    obtain ⟨i,hi⟩ := Function.ne_iff.mp e
    have h : (act p (σ z * (σ u)⁻¹) x).val (a i) =
        (act p (σ z * (σ u)⁻¹) x).val (b i) := by
      change x.val ((σ z * (σ u)⁻¹) (a i)) = x.val ((σ z * (σ u)⁻¹) (b i))
      rw [(hσ _ _ _).1,(hσ _ _ _).2 hi,hx']
    rw [hz _ i h,mul_zero]
  simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] using
    cardinal_of_samples W f v hv he

theorem low_pinned [Fintype A] [Nonempty A] [DecidableEq A] [CharZero K]
    {W : Submodule K (Content p → K)} (hs : stable W)
    (h : Module.finrank K W < 2^r) : W ≤ pinned K p (4 * Fintype.card A * r) := by
  classical
  by_contra hn
  let l := Fintype.card A * (2*r)
  have hl : l ≤ 4 * Fintype.card A * r / 2 + 1 := by
    unfold l
    have he : 4 * Fintype.card A * r = Fintype.card A * (2*r)*2 := by ring
    rw [he]; omega
  obtain ⟨w,a,b,hw,hnw,ha,hb,hab,hz⟩ := differences hs hn l hl
  have hw' : w ≠ 0 := fun he => hnw (he.symm ▸ Submodule.zero_mem _)
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hw'
  obtain ⟨v,hv⟩ := Fintype.exists_le_card_fiber_of_mul_le_card
    (fun j => x.val (a j)) (n := 2*r) (by rw [Fintype.card_fin])
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Bool × Fin r) ≤ Fintype.card {j // x.val (a j) = v} by
      rw [Fintype.card_subtype,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
      exact hv)
  let g := fun z i => (e (z,i)).val
  have hg (z) : Function.Injective (g z) := fun i j he =>
    congrArg Prod.snd (e.injective (Subtype.ext he))
  have hne (i j) : g false i ≠ g true j :=
    fun he => Bool.false_ne_true (congrArg Prod.fst (e.injective (Subtype.ext he)))
  apply h.not_ge
  exact diagonal hs hw x hx (a := a ∘ g false) (hb.comp (hg false)) (ha.comp (hg true))
    (fun _ _ => hab _ _) (fun i j e => hne i j (ha e)) (fun _ _ => (hab _ _).symm)
    (fun i => (e (false,i)).property.trans (e (true,i)).property.symm)
    (fun y j => hz y (g false j))

end Word

namespace Tensor

open Word
variable {ι K : Type*} [Field K] [Fintype ι] [DecidableEq ι] {n : ℕ}
variable {I : ι → Type*} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
variable {p : ∀ i, Sym (I i) n} {X : (∀ i, Content (p i)) → K}

omit [Fintype ι] [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] in
theorem rows_stable (h : contentInvariant p X) (i : ι) : stable (rows X i) := by
  intro w hw σ
  unfold rows at *
  induction hw using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨x,rfl⟩ := hu
    refine Submodule.subset_span ⟨fun j => act _ σ⁻¹ (x j),?_⟩
    funext t
    let y := Function.update (fun j => act _ σ⁻¹ (x j)) i t
    have he : (fun j => act (p j) σ (y j)) = Function.update x i (act _ σ t) := by
      funext j
      by_cases e : j = i
      · subst j; simp [y]
      simp only [y,Function.update_of_ne e,← act_mul,inv_mul_cancel]
      rfl
    exact (h σ y).symm.trans (congrArg X he)
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul _ _ _ ha => exact Submodule.smul_mem _ _ ha

theorem rows_pinned [∀ i, Nonempty (I i)] [CharZero K] (h : contentInvariant p X)
    {r : ℕ} (hr : asymptoticRank X < 2^r) (i : ι) :
    rows X i ≤ pinned K (p i) (4 * Fintype.card (I i) * r) := by
  apply low_pinned (rows_stable h i)
  exact_mod_cast (rows_asymptotic X i).trans_lt hr

end Tensor
end InvariantTensorRank
