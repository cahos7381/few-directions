/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Symbolic.CertMixedAction

@[expose] public section
noncomputable section
open scoped Classical

namespace Directions.Critical

namespace Cert

namespace Mixed

structure Size where
  initial : ℕ
  bound : ℕ

structure Input (b : Size) (w : Window) (t : ℝ) (m : List ℕ) : Prop where
  window : MixedWindow m w false
  initial : n m 0 = b.initial
  single : n m 1 = 1
  many : 3 ≤ m.length
  total : b.bound ≤ m.sum
  pos : 0 < t
  ne1 : t ≠ 1
  ne2 : t ≠ 2

variable {w : Window} {t : ℝ} {r m : List ℕ} {d : Move}
  {R : Table} {Q : List V.Lit} {b : Size}

def Bad (b : Size) (R : Table) :=
  ∀ {w : Window} {t : ℝ} {m : List ℕ}, Input b w t m → MixedPrefix (counts R) m →
    Fits w t (counts R) (points R) → False

def Closed (b : Size) (R : Table) (d : Move) :=
  ∀ {w : Window} {t : ℝ} {m : List ℕ}, Input b w t m → MixedPrefix (counts R) m →
    Fits w t (counts R) (points R) →
    MixedPrefix (bump (counts R) (d.index (counts R))) m → False

def Reject (b : Size) (R : Table) (d : Move) (Q : List V.Lit) :=
  ∀ u ∈ Q, Bad b (put R (d.index (counts R)) u)

theorem nil (b : Size) (R : Table) (d : Move) : Reject b R d [] := by
  intro u hu
  simp at hu

theorem cons {u : V.Lit} (h : Bad b (put R (d.index (counts R)) u)) (k : Reject b R d Q) :
    Reject b R d (u::Q) := by
  intro v hv
  rcases List.mem_cons.mp hv with rfl|he
  · exact h
  exact k v he

theorem certify (b : Size) (R : Table) (d : Move) (Q : List V.Lit) (L : List Action)
    (hc : check R d Q L = true) (h : Reject b R d Q) : Closed b R d := by
  intro w t m H hr hs hp
  obtain ⟨u,hu,hh,h'⟩ := step H.window hr hs hp H.pos H.ne1 H.ne2 hc
  exact h u hu H hh h'

theorem advance_first (h : Closed b R .large) (hl : n (counts R) 0 < b.initial) : Bad b R := by
  intro w t m H hr hs
  exact h H hr hs (first hr (hl.trans_eq H.initial.symm))

theorem advance_second (h : Closed b R .fresh) (hl : (counts R).length = 2)
    (hf : n (counts R) 1 = 1) : Bad b R := by
  intro w t m H hr hs
  apply h H hr hs
  apply fresh hr H.window.pos (hl.trans_lt H.many)
  rw [hl,show 2-1=(1:ℕ) by decide,hf,H.single]

theorem advance_next (h : Closed b R .fresh) (k : Closed b R .more)
    (h1 : n (counts R) 0 = b.initial) (h2 : (counts R).sum < b.bound) : Bad b R := by
  intro w t m H hr hs
  rcases further hr H.window.pos (h1.trans H.initial.symm) (h2.trans_le H.total) with e|e
  · exact h H hr hs e
  exact k H hr hs e

end Mixed

end Cert

end Directions.Critical
