module

public import InvariantTensorRank.Signs

@[expose] public section
noncomputable section
namespace InvariantTensorRank
namespace Requests
open Tensor Word Equiv
open scoped Classical

variable {ι J M D Q : Type} {n : ℕ} {I : ι → Type}
variable {p : ∀ i, Sym (I i) n} {z : ∀ i, I i} {g : J → ∀ i, I i} {e : J × D ↪ Fin n}
variable {h : M → ∀ i, I i} {l : J → ι}

def complete (g : J → ∀ i, I i) (h : M → ∀ i, I i) (a : M → Tag e) : Prop :=
  ∀ j, ∃ r, a r = Sum.inr j ∧ h r = g j

def grouped (z : ∀ i, I i) (h : M → ∀ i, I i) (a : M → Tag e) (j : J) (T : ι → Prop) : Prop :=
  ∀ r, a r = Sum.inr j → ∀ i k, active z h r i → active z h r k → (T i ↔ T k)

theorem split_group {L : Layout p z g e} {a : M → Tag e}
    (hg : shared z g) (hl : ∀ j, active z g j (l j))
    (ha : compatible L h a) (hn : ¬ complete g h a) :
    ∃ j k, ∃ T : ι → Prop, T (l j) ∧ (∀ i, T i → active z g j i ∧ i ≠ k) ∧
        ordinary (active z g) l j k ∧ grouped z h a j T := by
  unfold complete at hn
  obtain ⟨j,hj⟩ := not_forall.mp hn
  by_cases hex : ∃ r, a r = Sum.inr j ∧ active z h r (l j)
  · obtain ⟨r,hr,hrl⟩ := hex
    have he (i) (hi : active z h r i) : h r i = g j i := by
      rw [ha.2 r i hi,hr]; rfl
    have hm : h r ≠ g j := fun eq => hj ⟨r,hr,eq⟩
    obtain ⟨k,hk⟩ := Function.ne_iff.mp hm
    have hnk : ¬ active z h r k := fun h => hk (he k h)
    have hkg : active z g j k := by
      unfold active at *
      exact fun eq => hk ((not_not.mp hnk).trans eq.symm)
    refine ⟨j,k,active z h r,hrl,?_,⟨hkg,fun e => hnk (e.symm ▸ hrl)⟩,?_⟩
    · intro i hi
      exact ⟨fun eq => hi ((he _ hi).trans eq),fun e => hnk (e ▸ hi)⟩
    intro s hs i k hi hk
    constructor
    · intro h
      have e := ha.1 r s i (hr.trans hs.symm) h hi
      exact e.symm ▸ hk
    · intro h
      have e := ha.1 r s k (hr.trans hs.symm) h hk
      exact e.symm ▸ hi
  obtain ⟨k,hk,hkl⟩ := hg j (l j)
  refine ⟨j,k,fun i => i = l j,rfl,fun i hi => hi.symm ▸ And.intro (hl j) hkl.symm,
    ⟨hk,hkl⟩,?_⟩
  intro r hr i k hi hk
  exact iff_of_false (fun e => hex ⟨r,hr,e ▸ hi⟩) (fun e => hex ⟨r,hr,e ▸ hk⟩)

abbrev Place (ι Q : Type) := Q × (ι → Bool)

def pack (y : ι → J → Q) (b : ι → J → ι → Bool) (i : ι) (j : J) :
    Place ι Q := (y i j,b i j)

theorem grouped_agree {e : J × Place ι Q ↪ Fin n} {a : M → Tag e} {j : J} {T : ι → Prop}
    (hg : grouped z h a j T) {y : ι → J → Q} {b : ι → J → ι → Bool} (k : ι)
    (hu : agree z h (pack y b) a) : agree z h (pack y (switch j k T b)) a := by
  intro r c hr i m hi hm
  have he := hu r c hr i m hi hm
  simp only [pack,Prod.mk.injEq] at he ⊢
  refine ⟨he.1,?_⟩
  unfold switch
  by_cases h' : c = j
  · subst c
    rw [hg r hr i m hi hm, he.2]
  simp [h',he.2]

variable [Fintype ι] [Fintype J]
variable {e' : J × Place ι Q ↪ Fin n}
variable (L : Layout p z g e') (h : M → ∀ i, I i) (l : J → ι) (d : Q)

def score (K : Type*) [Field K] (a : M → Tag e') (y : ι → J → Q) (b : ι → J → ι → Bool) : K :=
  if compatible L h a ∧ agree z h (pack y b) a then mass d (active z g) l K y b else 0

theorem cancellation [DecidableEq ι] (K : Type*) [Field K] [CharZero K] {a : M → Tag e'}
    (hg : shared z g) (hl : ∀ j, active z g j (l j))
    (hn : ¬ complete g h a) (y : ι → J → Q) : ∑ b, score L h l d K a y b = 0 := by
  by_cases hc : compatible L h a
  · obtain ⟨j,k,T,ht,hs,hk,hg⟩ := split_group hg hl hc hn
    have he (b : ι → J → ι → Bool) :
        score L h l d K a y (switch j k T b) = -score L h l d K a y b := by
      have ha : agree z h (pack y (switch j k T b)) a ↔ agree z h (pack y b) a :=
        ⟨fun hv => (switch_involution j k T b) ▸ grouped_agree hg k hv, grouped_agree hg k⟩
      simp only [score,ha,mass_switch d (active z g) l K ht hs hk,neg_ite,neg_zero]
    let s := ∑ b, score L h l d K a y b
    have hh : -s = s := by
      unfold s
      rw [← Finset.sum_neg_distrib]
      exact Fintype.sum_equiv (switch_involution j k T).toPerm _ _ fun b => (he b).symm
    have hh' : (2 : K) * s = 0 := by rw [two_mul,← neg_eq_iff_add_eq_zero]; exact hh
    exact (mul_eq_zero.mp hh').resolve_left (by norm_num)
  simp [score,hc]

end Requests
end InvariantTensorRank
