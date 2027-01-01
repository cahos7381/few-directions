/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Singleton.CertSingleConstraints

@[expose] public section
noncomputable section
open scoped Classical

namespace Directions.Critical

namespace Cert

namespace Single

open IndexedSpokes

structure Mode where
  aa : Bool
  exc : List ℤ

/-- Leaf checks use only the elementary operations certified above. -/
inductive Action where
  | parallel
  | line
  | stop (c : Refutation)
  | go (i : ℕ) (mult : List ℤ)

def verify (b : Mode) (P Q : Prefix) (a : V) : Action → Bool
  | .parallel => a.d.vanishes
  | .line => four (append P a) P.length
  | .stop c => (data (append P a) P.length b.exc).check c
  | .go i q => decide (i < Q.length) && (atIndex Q i).reduces a q

def check (b : Mode) (P Q : Prefix) (L : List Action) :=
  pairCheck (verify b P Q) (targets (atIndex P) P.length b.aa) L

variable {b : Mode} {P Q : Prefix} {C : IndexedSpokes} {l : ℤ} {w : ℕ → ℂ} {t : ℝ}

structure Case (b : Mode) (C : IndexedSpokes) (l : ℤ) (w : ℕ → ℂ) (t : ℝ) : Prop where
  window : C.SingleWindow l w
  pos : 0 < t
  exc : ∀ k ∈ b.exc, t ≠ (k:ℝ)
  mode : b.aa = true → C.AllA
  ne : turn (w 0) (w 1) (w 2) ≠ 0

theorem step (H : Case b C l w t) (h : Fits w t (atIndex P) P.length)
    (hl : 4 ≤ P.length) (hm : P.length < 9) {L : List Action}
    (hc : check b P Q L = true) :
    ∃ u ∈ Q, Fits w t (atIndex (P++[u])) (P++[u]).length := by
  obtain ⟨a,ha,hz⟩ := targets_complete H.window h hl hm H.mode H.ne
  obtain ⟨c,he⟩ := pairCheck_get (f:=verify b P Q) (r:=L) hc ha
  cases c with
  | parallel =>
    obtain ⟨d,hd,hn⟩ := hz.denom
    exact False.elim (hn (hd.vanish he))
  | line => exact False.elim (no_four H.window (extend h hz) hl hm he)
  | stop c =>
    exact False.elim (Problem.refute (data_holds H.window (extend h hz) hm H.exc) H.pos c he)
  | go i q =>
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq,atIndex] at he
    obtain ⟨hi,hv⟩ := he
    rw [List.getElem?_eq_getElem hi] at hv
    exact ⟨Q[i],List.getElem_mem hi,extendLit h (hz.reduce _ q hv)⟩

def Bad (b : Mode) (P : Prefix) : Prop :=
  ∀ {C : IndexedSpokes} {l : ℤ} {w : ℕ → ℂ} {t : ℝ}, Case b C l w t →
    Fits w t (atIndex P) P.length → False

def Reject (b : Mode) (P Q : Prefix) := ∀ u ∈ Q, Bad b (P++[u])

theorem nil (b : Mode) (P : Prefix) : Reject b P [] := by
  intro u hu
  simp at hu

theorem cons {a : V.Lit} (h : Bad b (P++[a])) (k : Reject b P Q) : Reject b P (a::Q) := by
  intro u hu
  rcases List.mem_cons.mp hu with rfl|he
  · exact h
  exact k u he

theorem certify (b : Mode) (P Q : Prefix) (L : List Action) (hl : 4 ≤ P.length)
    (hm : P.length < 9) (hc : check b P Q L = true) (h : Reject b P Q) : Bad b P := by
  intro C l w t H hf
  obtain ⟨u,hu,hw⟩ := step H hf hl hm hc
  exact h u hu H hw

end Single

end Cert

end Directions.Critical
