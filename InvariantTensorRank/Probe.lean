module

public import InvariantTensorRank.Complete

@[expose] public section
noncomputable section
namespace InvariantTensorRank
namespace Requests
open Tensor Word Equiv
open scoped Classical

variable {ι J M Q : Type} {n : ℕ} {I : ι → Type}
variable {p : ∀ i, Sym (I i) n} {z : ∀ i, I i} {g : J → ∀ i, I i}
variable {e : J × Place ι Q ↪ Fin n}
variable [Fintype ι] [DecidableEq ι] [Fintype J] [Fintype M] [Fintype Q]
variable [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
variable (L : Layout p z g e) (l : J → ι) (d : Q) (K : Type*) [Field K]

def probe (i : ι) (y : J → Q) (x : Content (p i)) : K :=
  ∑ b : J → ι → Bool, if x = L.word i (fun j => (y j,b j)) then
    ∏ j, atom d (active z g) l K i j (y j) (b j) else 0

def extract : ((∀ i, Content (p i)) → K) →ₗ[K] ((ι → J → Q) → K) where
  toFun X := localMap X (probe L l d K)
  map_add' X Y := by ext; simp [localMap,add_mul,Finset.sum_add_distrib]
  map_smul' c X := by ext; simp [localMap,mul_assoc,Finset.mul_sum]

omit [Fintype Q] in
theorem extract_apply (X : (∀ i, Content (p i)) → K) (y : ι → J → Q) :
    extract L l d K X y =
      ∑ b, X (fun i => L.word i (pack y b i)) * mass d (active z g) l K y b := by
  change localMap _ _ _ = _
  unfold localMap probe
  simp_rw [Fintype.prod_sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  let Y := fun i => L.word i (pack y b i)
  rw [Fintype.sum_eq_single Y]
  · exact congrArg (fun a => X Y * a) (Finset.prod_congr rfl fun i _ => ite_eq_left rfl)
  intro x hx
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi))

theorem extract_tags [Nonempty ι] (h : M → ∀ i, I i) (hs : shared z h) (y : ι → J → Q) :
    extract L l d K (incidence p z K h) y =
      ∑ a : M → Tag e, ∑ b, score L h l d K a y b := by
  rw [extract_apply]
  simp_rw [incidence_tags L h _ K hs,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr (by ext; simp) fun a _ => Finset.sum_congr rfl fun b _ => ?_
  unfold score
  split_ifs <;> simp

variable [CharZero K] [Nonempty ι]

theorem extract_zero (hg : shared z g) (hl : ∀ j, active z g j (l j))
    (h : M → ∀ i, I i) (hs : shared z h) (hn : ∀ a : M → Tag e, ¬ complete g h a) :
    extract L l d K (incidence p z K h) = 0 := by
  funext y
  rw [extract_tags L l d K h hs]
  exact Finset.sum_eq_zero (fun a _ => cancellation L h l d K hg hl (hn a) y)

theorem extract_tag_count (hg : shared z g) (hl : ∀ j, active z g j (l j)) :
    extract L l d K (incidence p z K g) =
      ((Finset.univ.filter fun a : J → Tag e => complete g g a ∧ compatible L g a).card : K) •
        broadcast d (active z g) K := by
  funext y
  rw [extract_tags L l d K g hg,Pi.smul_apply,Nat.cast_smul_eq_nsmul,← Finset.sum_const]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : complete g g a
  · by_cases hc : compatible L g a
    · rw [ite_eq_left ⟨ha,hc⟩]
      exact complete_sum K d hl ha hc y
    simp [hc,score]
  rw [ite_eq_right (fun h => ha h.1)]
  exact cancellation L g l d K hg hl ha y

theorem extract_main (hg : shared z g) (hl : ∀ j, active z g j (l j)) :
    ∃ c : K, c ≠ 0 ∧ extract L l d K (incidence p z K g) =
      c • broadcast d (active z g) K := by
  let S := Finset.univ.filter fun a : J → Tag e => complete g g a ∧ compatible L g a
  have hpos : 0 < S.card := by
    refine Finset.card_pos.mpr ⟨Sum.inr, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,fun j => ⟨j,rfl,rfl⟩,fun _ _ _ he _ _ => Sum.inr.inj he,
      fun _ _ _ => rfl⟩⟩
  refine ⟨S.card,by exact_mod_cast hpos.ne',?_⟩
  exact extract_tag_count L l d K hg hl

end Requests
end InvariantTensorRank
