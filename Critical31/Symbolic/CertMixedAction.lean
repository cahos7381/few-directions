/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Symbolic.CertMixedLarge

@[expose] public section
noncomputable section
open scoped Classical

namespace Directions.Critical

namespace Cert

namespace Mixed

inductive Move
  | fresh
  | more
  | large

namespace Move
def index (r : List ℕ) : Move → ℕ
  | .fresh => r.length
  | .more => r.length-1
  | .large => 0

theorem le (d : Move) (r : List ℕ) : d.index r ≤ r.length := by
  cases d <;> simp [index]

def points (r : List ℕ) (f : Image) : Move → List V
  | .fresh => freshPoints r f r.length
  | .more => morePoints r f (r.length-1)
  | .large => largePoints r f

def room (r : List ℕ) : Move → Bool
  | .fresh => true
  | _ => decide (3 ≤ r.length)

end Move

inductive Action
  | parallel
  | stop (c : Refutation)
  | go (i : ℕ) (mult : List ℤ)

def verify (r : List ℕ) (f : Image) (j : ℕ) (Q : List V.Lit) (u : V) : Action → Bool
  | .parallel => u.d.vanishes
  | .stop c => (problem (bump r j) (next r f j u)).check c
  | .go i q => decide (i < Q.length) && ((Q[i]?.getD ⟨[],[],[]⟩).val.reduces u q)

def check (R : Table) (d : Move) (Q : List V.Lit) (L : List Action) : Bool :=
  let r := counts R
  let f := points R
  decide (2 ≤ n r 0) && decide (n r 1 = 1) && d.room r &&
    pairCheck (verify r f (d.index r) Q) (d.points r f) L

variable {w : Window} {f : Image} {t : ℝ} {r m : List ℕ} {i j a b : ℕ} {d : Move}
  {R : Table} {Q : List V.Lit}

theorem Frame.step (F : Frame w t r f) (hl : d.room r = true)
    (H : MixedFacts (bump r (d.index r)) w false) :
    ∃ u ∈ d.points r f, u.At t (w (d.index r) (n r (d.index r))) := by
  cases d with
  | fresh => exact F.fresh rfl H
  | more =>
    have hh := F.facts.two
    have hm : 3 ≤ r.length := of_decide_eq_true hl
    exact F.more (by omega : r.length-1+1=r.length) (by omega) H
  | large => exact F.large (of_decide_eq_true hl) H

theorem step (F : MixedWindow m w false) (hr : MixedPrefix (counts R) m)
    (hs : Fits w t (counts R) (points R))
    (h : MixedPrefix (bump (counts R) (d.index (counts R))) m)
    (ht : 0 < t) (hn1 : t ≠ 1) (hn2 : t ≠ 2) {L : List Action}
    (hc : check R d Q L = true) :
    ∃ u ∈ Q, let R' := put R (d.index (counts R)) u
             MixedPrefix (counts R') m ∧ Fits w t (counts R') (points R') := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hc
  have H : Frame w t (counts R) (points R) := ⟨F.sub _ hr,hs,hc.1.1.1,hc.1.1.2⟩
  obtain ⟨u,hu,he⟩ := H.step hc.1.2 (F.sub _ h)
  obtain ⟨s,hv⟩ := pairCheck_get hc.2 hu
  cases s with
  | parallel =>
    obtain ⟨x,hx,hx'⟩ := he.denom
    exact False.elim (hx' (hx.vanish hv))
  | stop c =>
    have h' := hs.next (d.le _) he
    exact False.elim (Problem.refute (holds (F.sub _ h) h' hn1 hn2) ht c hv)
  | go i q =>
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at hv
    obtain ⟨hi,hv⟩ := hv
    rw [List.getElem?_eq_getElem hi] at hv
    refine ⟨Q[i],List.getElem_mem hi,?_,hs.put (d.le _) (he.reduce _ q hv)⟩
    rwa [counts_put (d.le _)]

end Mixed

end Cert

end Directions.Critical
