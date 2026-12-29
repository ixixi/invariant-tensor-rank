module

public import InvariantTensorRank.Rows
public import Mathlib.LinearAlgebra.Lagrange

@[expose] public section
noncomputable section
namespace InvariantTensorRank
namespace Witness
open Tensor Polynomial
open scoped Classical
variable {K : Type*} [Field K]

def curve (x : Fin 3 → Bool) : K[X] :=
  if x 0 then
    (if x 1 then (if x 2 then X^2 else X) else (if x 2 then X else 1))
  else if x 1 then (if x 2 then X else 1) else (if x 2 then 1 else 0)

def table (t : K) (x : Fin 3 → Bool) := eval t (curve x)

theorem curve_rank {t : K} (ht : t ≠ 0) : rank (table t) ≤ 2 := by
  let v := fun (s : K) (b : Bool) => if b then s else 1
  refine rank_le ⟨![t⁻¹,-t⁻¹],fun j _ => (![v t,v 0] j),fun x => ?_⟩
  simp only [table,curve,Fin.sum_univ_two,Fin.prod_univ_three]
  cases h : x 0 <;> cases h' : x 1 <;> cases h'' : x 2 <;>
    simp [v,ht]
  field_simp

theorem curve_limit : rank (table (0:K)) ≤ 3 := by
  refine rank_le ⟨fun _ => 1,fun j i b => if b = decide (i = j) then 1 else 0,fun x => ?_⟩
  simp only [table,curve,Fin.sum_univ_three,Fin.prod_univ_three]
  cases h : x 0 <;> cases h' : x 1 <;> cases h'' : x 2 <;> simp

theorem curve_flat : 2 ≤ asymptoticRank (table (0:K)) := by
  let Y := table (0:K)
  let f := fun a : Bool => row Y 0 ![false,!a,false]
  have hf : ∀ a, f a ∈ rows Y 0 := fun _ => Submodule.subset_span ⟨_,rfl⟩
  have he (a b : Bool) : f a b = if b = a then 1 else 0 := by
    cases a <;> cases b <;> simp [f,row,Y,table,curve,Function.update]
  have h := cardinal_of_samples (rows Y 0) id f hf he
  rw [Fintype.card_bool] at h
  exact le_trans (by exact_mod_cast h) (rows_asymptotic Y 0)

theorem no_pair (a b c d : K) (y z u v : Bool → K)
    (h₀ : ∀ s t, (if s = t then 0 else 1) = a*y s*z t + b*u s*v t)
    (h₁ : ∀ s t, (if s = false ∧ t = false then 1 else 0) = c*y s*z t + d*u s*v t) :
    c = 0 := by
  let F := fun s t => (c*b-a*d)*u s*v t
  have hf (s t) : F s t = c*(if s = t then 0 else 1) -
      a*(if s = false ∧ t = false then 1 else 0) := by rw [h₀,h₁]; unfold F; ring
  have hh : F false false * F true true = F false true * F true false := by unfold F; ring
  simp [hf] at hh
  exact hh

theorem ordinary : rank (table (0:K)) = 3 := by
  apply le_antisymm curve_limit
  have h2 := curve_flat.trans (asymptotic_le_rank (table (0:K)))
  have hr : 2 ≤ rank (table (0:K)) := by exact_mod_cast h2
  by_contra! h
  have hh : rank (table (0:K)) = 2 := by omega
  obtain ⟨a,v,hv⟩ := (show Decomposes (table (0:K)) 2 by rw [← hh];exact rank_spec _)
  let A := fun j b => a j * v j 0 b
  have he (i s t : Bool) : table (0:K) ![i,s,t] =
      A 0 i * v 0 1 s * v 0 2 t + A 1 i * v 1 1 s * v 1 2 t := by
    rw [hv]
    simp [A,Fin.sum_univ_two,Fin.prod_univ_three,mul_assoc]
  have h₀ (s t : Bool) : (if s = t then (0:K) else 1) =
      A 0 false * v 0 1 s * v 0 2 t + A 1 false * v 1 1 s * v 1 2 t := by
    rw [← he]; cases s <;> cases t <;> simp [table,curve]
  have h₁ (s t : Bool) : (if s = false ∧ t = false then (1:K) else 0) =
      A 0 true * v 0 1 s * v 0 2 t + A 1 true * v 1 1 s * v 1 2 t := by
    rw [← he]; cases s <;> cases t <;> simp [table,curve]
  have hzero := no_pair _ _ _ _ _ _ _ _ h₀ h₁
  have hone := no_pair (A 1 false) (A 0 false) (A 1 true) (A 0 true) (v 1 1) (v 1 2)
    (v 0 1) (v 0 2) (fun s t => (h₀ s t).trans (add_comm _ _))
      (fun s t => (h₁ s t).trans (add_comm _ _))
  simpa [hzero,hone] using h₁ false false

variable (K) [CharZero K]

theorem interpolated (n : ℕ) :
    rank (power (table (0:K)) n) ≤ (2*n+1)*2^n := by
  let t := fun j : Fin (2*n+1) => ((j.val:K)+1)
  have ht (j) : t j ≠ 0 := by unfold t; rw [← Nat.cast_succ]; exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hi : Set.InjOn t ↑(Finset.univ : Finset (Fin (2*n+1))) := by
    intro a _ b _ h
    exact Fin.ext (Nat.cast_injective (add_right_cancel h))
  let c := fun j => eval 0 (Lagrange.basis Finset.univ t j)
  have he : power (table (0:K)) n = ∑ j, c j • power (table (t j)) n := by
    funext x
    let f := ∏ i, (curve (K := K) (fun j => x j i))
    have hd : f.natDegree ≤ 2*n := by
      refine (natDegree_prod_le _ _).trans ?_
      have hh (y : Fin 3 → Bool) : (curve (K := K) y).natDegree ≤ 2 := by
        unfold curve; split_ifs <;> simp
      simpa only [Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_comm n] using
        Finset.sum_le_card_nsmul Finset.univ
          (fun i => (curve (K := K) (fun j => x j i)).natDegree) 2 (fun _ _ => hh _)
    have hdeg : f.degree < ↑(Finset.univ : Finset (Fin (2*n+1))).card := by
      rw [Finset.card_univ,Fintype.card_fin]
      exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hd))
    have h := congrArg (eval (0:K)) (Lagrange.eq_interpolate (f := f) hi hdeg)
    simpa only [f,c,power,table,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Lagrange.interpolate_apply,
      eval_finsetSum,eval_prod,eval_mul,eval_C,mul_comm] using h
  rw [he]
  refine (rank_sum _ _).trans ?_
  simpa [smul_eq_mul] using Finset.sum_le_card_nsmul Finset.univ
    (fun j => rank (c j • power (table (t j)) n)) (2^n)
    (fun j _ => (rank_smul _ _).trans ((rank_power _ _).trans (Nat.pow_le_pow_left (curve_rank (ht j)) _)))

theorem limit_rank : asymptoticRank (table (0:K)) = 2 := by
  refine le_antisymm ?_ curve_flat
  let a := asymptoticRank (table (0:K))
  by_contra! h
  have hpos : 1 < a / 2 := (one_lt_div (by norm_num)).mpr h
  obtain ⟨k,hk⟩ := Filter.eventually_atTop.mp
    ((tendsto_pow_const_div_const_pow_of_one_lt 1 hpos).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1/3)))
  let n := k+1
  have hn : 0 < n := Nat.succ_pos _
  have ht := (div_lt_iff₀ (show 0 < (a/2)^n by positivity)).mp (hk n (by omega))
  rw [pow_one,div_pow] at ht
  have he := (asymptotic_pow (table (0:K)) hn).trans (Nat.cast_le.mpr (interpolated K n))
  push_cast at he
  have hl : a^n/2^n ≤ 2*(n:ℝ)+1 := (div_le_iff₀ (by positivity)).mpr he
  have hnr : (1:ℝ) ≤ n := by exact_mod_cast hn
  linarith

def words (n : ℕ) : (Fin 3 → Fin n → Bool) → K :=
  localMap (table (0:K)) (fun _ y b => if y = (fun _ => b) then 1 else 0)

theorem word_witness (n : ℕ) (hn : 0 < n) :
    Invariant (words K n) ∧ rank (words K n) = 3 ∧ asymptoticRank (words K n) = 2 ∧
      asymptoticRank (words K n) ^ (1+(1:ℝ)/2) < rank (words K n) := by
  have he : pull (words K n) (J := fun _ => Bool) (fun _ b _ => b) = table (0:K) := by
    have h (b c : Bool) : ((fun _ : Fin n => b) = fun _ => c) ↔ b = c :=
      ⟨fun h => congrFun h ⟨0,hn⟩,fun h => by rw [h]⟩
    funext x
    simp [words,pull,localMap,h,Finset.prod_boole,← funext_iff]
  have hr : rank (words K n) = 3 := (le_antisymm (localMap_rank _ _)
    ((congrArg rank he.symm).le.trans (rank_pull _ _))).trans ordinary
  have ha : asymptoticRank (words K n) = 2 := (le_antisymm (localMap_asymptotic _ _)
    ((congrArg asymptoticRank he.symm).le.trans (asymptotic_pull _ _))).trans (limit_rank K)
  refine ⟨?_,hr,ha,?_⟩
  · intro σ x
    unfold words localMap
    refine Finset.sum_congr rfl fun y _ => congrArg (table (0:K) y * ·)
      (Finset.prod_congr rfl fun i _ => ?_)
    apply if_congr _ rfl rfl
    exact ⟨fun h => funext fun a => by simpa using congrFun h (σ.symm a),
      fun h => funext fun j => congrFun h (σ j)⟩
  · rw [ha,hr,Nat.cast_ofNat]
    apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp
    rw [← Real.rpow_mul_natCast (by norm_num)]
    norm_num

end Witness
end InvariantTensorRank
