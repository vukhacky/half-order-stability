import HalfOrder.Near.N51.Rows

namespace HalfOrder.Near.Cluster.N51.Cover51
set_option Elab.async false
set_option maxHeartbeats 1200000

abbrev Key := ℤ × ℤ

def valid (p : Key) : Prop := -4 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 < 64

instance (p : Key) : Decidable (valid p) := by unfold valid; infer_instance

def code (p : Key) : ℕ := (p.1+4).toNat*64+p.2.toNat

theorem injective {p q : Key} (hp : valid p) (hq : valid q) (he : code p = code q) : p=q := by
  unfold valid at hp hq
  unfold code at he
  apply Prod.ext <;> omega

def mask : List Key → ℕ
  | [] => 0
  | p::t => 2^code p ||| mask t

theorem bit (v : List Key) (q : Key) (h : valid q) (hv : ∀ p ∈ v, valid p) :
    (mask v).testBit (code q) = true ↔ q ∈ v := by
  induction v with
  | nil => simp [mask]
  | cons p t ih =>
    have hp := hv p (by simp)
    have ht : ∀ x ∈ t, valid x := fun x hx => hv x (List.mem_cons_of_mem p hx)
    have ha : code p = code q ↔ q = p :=
      ⟨fun e => (injective hp h e).symm,fun e => by rw [e]⟩
    rw [mask,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,
      ha,ih ht,List.mem_cons]

def test (old a b : List Key) : Bool :=
  (old.all fun p => decide (valid p)) &&
  ((a++b).all fun p => decide (valid p)) &&
  (mask old == mask (a++b)) && decide ((a++b).length = 1027)

theorem cover {old a b : List Key} (h : test old a b = true) :
    (∀ p, p ∈ old ↔ p ∈ a++b) ∧ (a++b).length = 1027 := by
  simp only [test,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨h1,h2⟩,he⟩,hc⟩ := h
  refine ⟨fun p => ?_,hc⟩
  by_cases hp : valid p
  · rw [← bit old p hp h1,← bit (a++b) p hp h2,he]
  · exact iff_of_false (fun h => hp (h1 p h)) (fun h => hp (h2 p h))

theorem transfer (old a b : List Key) (ha : Rows a) (hb : Rows b)
    (h : test old a b = true) : Rows old := by
  intro i j hj
  exact Rows.append ha hb (((cover h).1 (i,j)).mp hj)

theorem ok : true = true := rfl

#print axioms cover
#print axioms transfer
end HalfOrder.Near.Cluster.N51.Cover51
