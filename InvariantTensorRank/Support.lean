module

public import InvariantTensorRank.Extraction
public import InvariantTensorRank.Absorb

@[expose] public section
noncomputable section
namespace InvariantTensorRank
namespace Requests
open Tensor Word
open scoped Classical

variable {K : Type*} [Field K]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n : ℕ} {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
variable {p : ∀ i, Sym (I i) n} {z : ∀ i, I i}
variable {s : Finset ((∀ i, I i) → ℕ)} {c : ((∀ i, I i) → ℕ) → K}
variable {X : (∀ i, Content (p i)) → K}
variable {m : (∀ i, I i) → ℕ} {u t : ℕ}

omit [∀ i, DecidableEq (I i)] in
theorem support_card (hs : supportBound p z s c u) :
    (s.card : ℝ) ≤ 2 ^ (Fintype.card (∀ i, I i) * u) := by
  have h (m : s) (a : ∀ i, I i) : m.val a ≤ u :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)).trans
      (hs _ m.property).1.1
  let f := fun (m : s) a => (⟨_,Nat.lt_succ_of_le (h m a)⟩ : Fin (u+1))
  have hi : Function.Injective f := by
    intro a b he
    exact Subtype.ext (funext fun j => congrArg Fin.val (congrFun he j))
  have hc := Fintype.card_le_of_injective f hi
  rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin] at hc
  rw [Nat.mul_comm,pow_mul]
  exact_mod_cast hc.trans (Nat.pow_le_pow_left (show u+1 ≤ 2^u from Nat.lt_two_pow_self) _)

theorem empty_diagram (p : ∀ i, Sym (I i) n) (z : ∀ i, I i) (K : Type*) [Field K]
    (hm : (∑ a, m a) = 0) (x : ∀ i, Content (p i)) : diagram p z K m x = 1 := by
  let _inst : IsEmpty (Tickets m) := Fintype.card_eq_zero_iff.mp ((ticket_count _).trans hm)
  have hf (f : Tickets m → Fin n) : legal p z Sigma.fst f x :=
    ⟨fun j => isEmptyElim j,fun j => isEmptyElim j⟩
  rw [diagram,incidence_sum]
  simp [hf]

theorem empty_rank (hs : supportBound p z s c 0)
    (hx : X = ∑ a ∈ s, c a • diagram p z K a) : rank X ≤ 1 := by
  apply Tensor.rank_le
  refine ⟨fun _ => ∑ a ∈ s, c a, fun _ _ _ => 1, fun x => ?_⟩
  rw [hx,Finset.sum_apply]
  simp only [Pi.smul_apply,smul_eq_mul,Finset.prod_const_one,Fintype.sum_unique,mul_one]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [empty_diagram p z K (Nat.eq_zero_of_le_zero (hs m hm).1.1),mul_one]

variable [Nonempty ι]

theorem network_volume (K : Type*) [Field K] (hm : shared z (M := Tickets m) Sigma.fst)
    (t : ℕ) : (2 : ℝ)^((∑ a, m a) * t) ≤ asymptoticRank (network z K m t) ^ Fintype.card ι := by
  have h := broadcast_volume K (fun _ : Fin t => false)
    (fun (j : Tickets m) i => j.1 i ≠ z i) hm
  simp only [ticket_count,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    Nat.cast_pow,Nat.cast_ofNat,← pow_mul,Nat.mul_comm t] at h
  exact h

end Requests
end InvariantTensorRank
