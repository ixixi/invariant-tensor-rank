module

public import InvariantTensorRank.Unlabelled

@[expose] public section
noncomputable section
namespace InvariantTensorRank.Requests
open Word
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {I : ι → Type} [∀ i, DecidableEq (I i)] {n : ℕ}
  (p : ∀ i, Sym (I i) n) (z : ∀ i, I i) {M : Type}

omit [DecidableEq ι] in
/-- A request with no participants contributes a factor equal to the length. -/
theorem empty_request [Fintype M] (K : Type*) [Field K] (g : M → ∀ i, I i)
    (j : M) (hj : g j = z) :
    incidence p z K g = (n : K) • incidence p z K (fun a : {a // a ≠ j} => g a.val) := by
  simpa [target,occupied,hj] using
    (singleton (K := K) p z g j (Classical.arbitrary ι) (by simp [hj]))

omit [DecidableEq ι] in
/-- The quantifier used to extract shared indices means at least two participants. -/
theorem shared_iff_card (g : M → ∀ i, I i) :
    shared z g ↔ ∀ j, 2 ≤ (Finset.univ.filter fun i => g j i ≠ z i).card := by
  simp only [shared,show (2:ℕ) = 1+1 from rfl,← Nat.lt_iff_add_one_le,Finset.one_lt_card_iff,
    Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro h j
    obtain ⟨a,ha,_⟩ := h j (Classical.arbitrary ι)
    obtain ⟨b,hb,hne⟩ := h j a
    exact ⟨b,a,hb,ha,hne⟩
  · intro h j i
    obtain ⟨a,b,ha,hb,hne⟩ := h j
    by_cases he : a = i
    · exact ⟨b,hb,he ▸ hne.symm⟩
    exact ⟨a,ha,he⟩

variable [∀ i, Fintype (I i)]

/-- Unlabelled placements are exactly families of sets of prescribed sizes.
Two distinct types must have disjoint sets if they share a participant. -/
theorem unlabelled_sets (m : (∀ i, I i) → ℕ) (h : shared z (M := Tickets m) Sigma.fst)
    (x : ∀ i, Content (p i)) :
    unlabelledCount p z m x =
      Fintype.card {S : (∀ i, I i) → Finset (Fin n) //
        (∀ a, (S a).card = m a) ∧
        (∀ a i, a i ≠ z i → ∀ j ∈ S a, a i = (x i).val j) ∧
        (∀ a b, a ≠ b → ∀ i, a i ≠ z i → b i ≠ z i → Disjoint (S a) (S b))} := by
  let A := {S : (∀ i, I i) → Finset (Fin n) //
    (∀ a, (S a).card = m a) ∧
    (∀ a i, a i ≠ z i → ∀ j ∈ S a, a i = (x i).val j) ∧
    (∀ a b, a ≠ b → ∀ i, a i ≠ z i → b i ≠ z i → Disjoint (S a) (S b))}
  let B := {s : ∀ a, Sym (Fin n) (m a) // legal p z Sigma.fst (canonical m s) x}
  have hv {r : ℕ} (w : Sym (Fin n) r) :
      Finset.univ.val.map (rep w) = (w : Multiset (Fin n)) :=
    congrArg (fun s : Sym (Fin n) r => (s : Multiset (Fin n))) (profile_rep w)
  have hm {r : ℕ} (w : Sym (Fin n) r) (j : Fin n) :
      j ∈ (w : Multiset (Fin n)) ↔ ∃ i, rep w i = j := by
    rw [← hv w]
    simp
  have hn {r : ℕ} (w : Sym (Fin n) r) :
      (w : Multiset (Fin n)).Nodup ↔ Function.Injective (rep w) := by
    rw [← hv w,Multiset.nodup_map_iff_inj_on Finset.univ.nodup]
    simp [Function.Injective]
  let f : A → ∀ a, Sym (Fin n) (m a) := fun S a => ⟨(S.val a).val,S.property.1 a⟩
  have hf (S : A) : legal p z Sigma.fst (canonical m (f S)) x := by
    have hmem (a : ∀ i, I i) (i : Fin (m a)) : rep (f S a) i ∈ S.val a :=
      (hm _ _).mpr ⟨i,rfl⟩
    constructor
    · rintro ⟨a,j⟩ ⟨b,k⟩ i he ha hb
      by_cases hab : a = b
      · subst b
        exact congrArg (Sigma.mk a) ((hn (f S a)).mp (S.val a).nodup he)
      change rep (f S a) j = rep (f S b) k at he
      exact False.elim (Finset.disjoint_left.mp (S.property.2.2 a b hab i ha hb)
        (hmem a j) (he.symm ▸ hmem b k))
    · rintro ⟨a,j⟩ i ha
      exact S.property.2.1 a i ha _ (hmem a j)
  let F : A → B := fun S => ⟨f S,hf S⟩
  have hi : Function.Injective F := by
    intro S T he
    exact Subtype.ext (funext fun a => Finset.val_inj.mp
      (congrArg (fun w : B => (w.val a : Multiset (Fin n))) he))
  have hs : Function.Surjective F := by
    intro s
    have hnod (a : ∀ i, I i) : (s.val a : Multiset (Fin n)).Nodup := by
      refine (hn _).mpr ?_
      intro j k he
      obtain ⟨i,ha,_⟩ := h ⟨a,j⟩ (Classical.arbitrary ι)
      exact eq_of_heq (Sigma.mk.inj (s.property.1 ⟨a,j⟩ ⟨a,k⟩ i he ha ha)).2
    let S : (∀ i, I i) → Finset (Fin n) := fun a => ⟨s.val a,hnod a⟩
    refine ⟨⟨S,fun a => (s.val a).property,?_,?_⟩,Subtype.ext (funext fun a => Sym.ext rfl)⟩
    · intro a i ha j hj
      obtain ⟨k,rfl⟩ := (hm (s.val a) j).mp hj
      exact s.property.2 ⟨a,k⟩ i ha
    · intro a b hab i ha hb
      apply Finset.disjoint_left.mpr
      intro j hja hjb
      obtain ⟨u,hu⟩ := (hm (s.val a) j).mp hja
      obtain ⟨v,hv⟩ := (hm (s.val b) j).mp hjb
      exact hab (congrArg Sigma.fst (s.property.1 ⟨a,u⟩ ⟨b,v⟩ i (hu.trans hv.symm) ha hb))
  exact Fintype.card_congr (Equiv.ofBijective F ⟨hi,hs⟩).symm

end InvariantTensorRank.Requests
