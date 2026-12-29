module

public import InvariantTensorRank.Bundle

@[expose] public section
noncomputable section
namespace InvariantTensorRank
namespace Tensor
open scoped Classical
variable {ι J K : Type*} [Field K] [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
variable {I : J → ι → Type*} [∀ j i, Fintype (I j i)] {n : J → ℕ}

def productInvariant (X : (∀ i j, Fin (n j) → I j i) → K) : Prop :=
  ∀ (σ : ∀ j, Equiv.Perm (Fin (n j))) (x : ∀ i j, Fin (n j) → I j i),
    X (fun i j => x i j ∘ σ j) = X x

variable (v r : J → ℕ) (p : ℕ)

def grouped (X : (∀ i j, Fin (p*v j+r j) → I j i) → K) (w : ∀ i j, Fin (r j) → I j i) :
    (∀ i, Fin p → ∀ j, Fin (v j) → I j i) → K :=
  pull X (fun i y j => Fin.append (fun t : Fin (p*v j) =>
    y (finProdFinEquiv.symm t).1 j (finProdFinEquiv.symm t).2) (w i j))

omit [Field K] [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] [∀ j i, Fintype (I j i)] in
theorem grouped_invariant {X : (∀ i j, Fin (p*v j+r j) → I j i) → K}
    (hX : productInvariant X) (w : ∀ i j, Fin (r j) → I j i) :
    Invariant (grouped v r p X w) := by
  intro σ x
  let e (j) : Equiv.Perm (Fin (p*v j)) := finProdFinEquiv.symm.trans
    ((Equiv.prodCongr σ (Equiv.refl (Fin (v j)))).trans finProdFinEquiv)
  let f (j) : Equiv.Perm (Fin (p*v j+r j)) := finSumFinEquiv.symm.trans
    ((Equiv.sumCongr (e j) (Equiv.refl (Fin (r j)))).trans finSumFinEquiv)
  let y := fun i j => Fin.append (fun t : Fin (p*v j) =>
    x i (finProdFinEquiv.symm t).1 j (finProdFinEquiv.symm t).2) (w i j)
  refine Eq.trans ?_ (hX f y)
  unfold grouped pull
  congr 1
  funext i j a
  induction a using Fin.addCases with
  | left a =>
    have h (u : Fin p) (v : Fin (v j)) : (finProdFinEquiv (u,v)).divNat = u ∧ (finProdFinEquiv (u,v)).modNat = v := by
      exact ⟨congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (u,v)),congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (u,v))⟩
    simp [y,f,e, (h _ _).1,(h _ _).2]
  | right a => simp [y,f,e]

theorem rank_grouped (X : (∀ i j, Fin (p*v j+r j) → I j i) → K) :
    rank X ≤ ∑ w : ∀ i j, Fin (r j) → I j i, rank (grouped v r p X w) := by
  let tail := fun i (x : ∀ j, Fin (p*v j+r j) → I j i) j t => x j (Fin.natAdd (p*v j) t)
  let head := fun i (x : ∀ j, Fin (p*v j+r j) → I j i) (a : Fin p) j (b : Fin (v j)) =>
    x j (Fin.castAdd (r j) (finProdFinEquiv (a,b)))
  let Y (w : ∀ i j, Fin (r j) → I j i) (x : ∀ i j, Fin (p*v j+r j) → I j i) : K :=
    if (fun i => tail i (x i)) = w then X x else 0
  have e : (∑ w, Y w) = X := by ext x; simp [Finset.sum_apply,Y]
  refine (congrArg rank e.symm).le.trans ((rank_sum _ _).trans (Finset.sum_le_sum ?_))
  intro w _
  obtain ⟨a,b,hb⟩ := rank_spec (grouped v r p X w)
  refine rank_le ⟨a,fun j i x => if tail i x = w i then b j i (head i x) else 0,fun x => ?_⟩
  simp only [Y,Finset.prod_ite_zero,Finset.mem_univ,forall_true_left]
  by_cases hw : (fun i => tail i (x i)) = w
  · subst w
    have he (j) (t : Fin (p*v j)) : finProdFinEquiv (t.divNat,t.modNat) = t := finProdFinEquiv.apply_symm_apply _
    simpa [he,grouped,pull,head,tail,Fin.append_castAdd_natAdd] using hb (fun i => head i (x i))
  · have h : ¬∀ i, tail i (x i) = w i := fun he => hw (funext he)
    simp [hw,h]

theorem residual_card {D : ℕ} (hD : ∀ j, Fintype.card (∀ i, I j i) ≤ D) :
    Fintype.card (∀ i j, Fin (r j) → I j i) ≤ D ^ ∑ j, r j := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_pi]
  rw [Finset.prod_comm,← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod fun j _ => by
    rw [Finset.prod_comm,Finset.prod_const,Finset.card_univ,Fintype.card_fin,← Fintype.card_pi]
    exact Nat.pow_le_pow_left (hD j) _

end Tensor
open Tensor
universe u
variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]

theorem uniform_constant (I : ι → Type*) [∀ i, Fintype (I i)] {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (K : Type u) [Field K] [CharZero K] (p : ℕ)
      (X : (∀ i, Fin p → I i) → K), Invariant X →
    (rank X : ℝ) ≤ C * (2 ^ ε) ^ p * asymptoticRank X := by
  obtain ⟨k,hk⟩ := uniform.{u} I hε
  let D := Fintype.card (∀ i, I i) + 1
  have hD : 1 ≤ (D : ℝ) := by unfold D; norm_cast; omega
  refine ⟨(D : ℝ)^k,one_le_pow₀ hD,fun K _ _ p X hX => ?_⟩
  have hu : 1 ≤ (2 : ℝ)^ε := Real.one_le_rpow (by norm_num) hε.le
  have ha := asymptotic_nonneg X
  by_cases hp : k ≤ p
  · have h := hk K p hp X hX
    rw [Real.rpow_mul_natCast (by norm_num)] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hD)) ha)
  by_cases hz : X = 0
  · rw [(Tensor.rank_zero_iff _).mpr hz,Nat.cast_zero]
    positivity
  have hb : (rank X : ℝ) ≤ (D : ℝ)^k := by
    have h : rank X ≤ D ^ p := (rank_le_card X).trans ((card_words I p).le.trans
      (Nat.pow_le_pow_left (Nat.le_succ _) _))
    exact_mod_cast h.trans (Nat.pow_le_pow_right (show 0 < D by unfold D;omega) (by omega : p ≤ k))
  exact (hb.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hu))).trans
    (le_mul_of_one_le_right (by positivity) (one_le_asymptotic hz))

/-- A uniform bound under the direct product of the simultaneous permutation groups. -/
theorem product_control (I : J → ι → Type*) [∀ j i, Fintype (I j i)]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (K : Type u) [Field K] [CharZero K]
      (n : J → ℕ) (X : (∀ i j, Fin (n j) → I j i) → K), productInvariant X →
      (rank X : ℝ) ≤ C * (2 ^ ε) ^ (∑ j, n j) * asymptoticRank X := by
  classical
  let a := (2 : ℝ) ^ (ε/2)
  have ha : 1 < a := Real.one_lt_rpow (by norm_num) (by positivity)
  have ha' : 0 < a := by linarith
  obtain ⟨d,hd⟩ := (Set.finite_range (fun j => Fintype.card (∀ i, I j i))).bddAbove
  let D := d+1
  have hD : 1 ≤ (D : ℝ) := by unfold D; norm_cast; omega
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt ((D : ℝ) ^ Fintype.card J) ha
  let M := m+1
  have hM : 0 < M := Nat.succ_pos _
  have hpow : (D : ℝ) ^ Fintype.card J ≤ a ^ M := hm.le.trans
    (pow_le_pow_right₀ ha.le (Nat.le_succ _))
  choose B hB hb using fun v : J → Fin (M+1) => uniform_constant.{u}
    (fun i => ∀ j, Fin (v j).val → I j i) (show 0 < ε/2 by positivity)
  obtain ⟨b,hb'⟩ := (Set.finite_range B).bddAbove
  let C := max b 1
  have hC : 1 ≤ C := le_max_right _ _
  refine ⟨C * (D : ℝ)^M,one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hD),
    fun K _ _ n X hX => ?_⟩
  let l := ∑ j, n j
  obtain ⟨p,v,r,en,hp,hr⟩ := bundle_blocks n hM
  let V := fun j => (v j).val
  subst n
  have hα := asymptotic_nonneg X
  let R := C * a ^ l * asymptoticRank X
  have hC' : 0 ≤ C := zero_le_one.trans hC
  have hR : 0 ≤ R := by unfold R; positivity
  have hW (w) : (rank (grouped V r p X w) : ℝ) ≤ R := by
    refine (hb v K p _ (grouped_invariant V r p hX w)).trans ?_
    exact mul_le_mul (mul_le_mul ((hb' (Set.mem_range_self v)).trans (le_max_left _ _))
      (pow_le_pow_right₀ ha.le hp) (by positivity) (by positivity)) (asymptotic_pull X _)
      (asymptotic_nonneg _) (by positivity)
  have hu (j : J) : Fintype.card (∀ i, I j i) ≤ D :=
    (hd (Set.mem_range_self j)).trans (Nat.le_succ _)
  have hcard : (Fintype.card (∀ i j, Fin (r j) → I j i) : ℝ) ≤ (D : ℝ)^M * a^l :=
    le_trans (by exact_mod_cast residual_card r hu) (residual_power_bound hD ha.le hM hpow hr)
  have he : (2 : ℝ)^ε = a*a := by
    unfold a
    rw [← Real.rpow_add (by norm_num),add_halves]
  rw [he,mul_pow]
  refine (Nat.cast_le.mpr (rank_grouped V r p X)).trans ?_
  rw [Nat.cast_sum]
  have hsum := Finset.sum_le_card_nsmul Finset.univ _ R (fun w _ => hW w)
  rw [Finset.card_univ,nsmul_eq_mul] at hsum
  exact hsum.trans ((mul_le_mul_of_nonneg_right hcard hR).trans_eq (by unfold R l; ring))

end InvariantTensorRank
