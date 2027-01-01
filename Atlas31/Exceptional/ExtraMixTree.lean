/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Exceptional.ExtraMixTerminal

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Reusing a truncated first ray and filling it only after the remaining rays are complete. -/

namespace Cert.Mixed.Extras

variable {m r : List ℕ} {w : Window} {f : Image} {R : Table}
  {t x y : ℝ} {z u v : ℂ} {i j a b : ℕ}

variable {d : Move} {b : Bool} {Q : List V.Lit}

def Fixed (r m : List ℕ) : Prop :=
  r.length = m.length ∧ n r (r.length-1) = n m (r.length-1)

theorem Fixed.first_step (h : Fixed r m) (hr : MixedPrefix r m) : Fixed (bump r 0) m := by
  have ht := hr.two
  have he : (bump r 0).length = r.length := by rw [length_bump,ite_eq_right (by omega)]
  rw [Fixed,he,n_bump (Nat.zero_le _),ite_eq_right (by omega)]
  exact h

theorem Fixed.equal (h : Fixed r m) (hr : MixedPrefix r m) (hf : n r 0 = n m 0) :
    r=m := by
  apply List.ext_getElem h.1
  intro i hi hi'
  have he : n r i = n m i := by
    rcases eq_or_ne i 0 with rfl|hh
    · exact hf
    rcases eq_or_ne i (r.length-1) with rfl|hh'
    · exact h.2
    exact hr.same i (by omega) (by omega)
  simpa only [n,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hi',Option.getD_some] using he

def filling : Move → Bool
  | .large => true
  | _ => false

/-- At a free node both ends may be truncated. At a fixed node only
the first ray is still allowed to grow. -/
def Node (b : Bool) (R : Table) := ∀ {m w t}, Assumptions m w t →
    MixedPrefix (counts R) m → Fits w t (counts R) (points R) →
    (b=true → Fixed (counts R) m) → Result m w

def Arrow (R : Table) (d : Move) := ∀ {m w t}, Assumptions m w t →
    MixedPrefix (counts R) m → Fits w t (counts R) (points R) →
    (filling d=true → Fixed (counts R) m) →
    MixedPrefix (bump (counts R) (d.index (counts R))) m → Result m w

def Children (R : Table) (d : Move) (Q : List V.Lit) :=
  ∀ u ∈ Q, Node (filling d) (put R (d.index (counts R)) u)

theorem empty (R : Table) (d : Move) : Children R d [] := by
  intro u hu
  simp at hu

theorem join {u : V.Lit} (h : Node (filling d) (put R (d.index (counts R)) u))
    (k : Children R d Q) : Children R d (u::Q) := by
  intro v hv
  rcases List.mem_cons.mp hv with rfl|hh
  · exact h
  exact k v hh

theorem transit (R : Table) (d : Move) (Q : List V.Lit) (L : List Action)
    (hc : check R d Q L = true) (h : Children R d Q) : Arrow R d := by
  intro m w t H hr hf he hs
  obtain ⟨u,hu,hp,hq⟩ := step H.full.window hr hf hs H.pos H.one H.two hc
  apply h u hu H hp hq
  intro hd
  rw [counts_put (d.le _)]
  have hh := he hd
  cases d with
  | large => exact hh.first_step hr
  | fresh | more => contradiction

theorem close_tail (h : Terminal R) (H : Assumptions m w t)
    (hr : MixedPrefix (counts R) m) (hf : Fits w t (counts R) (points R))
    (he : Fixed (counts R) m) (h0 : n (counts R) 0 = n m 0) : Result m w := by
  obtain rfl := he.equal hr h0
  exact h H hf

theorem last (h : Terminal R) (hc : 5 ≤ n (counts R) 0) : Node true R := by
  intro m w t H hr hf he
  exact close_tail h H hr hf (he rfl)
    ((hr.le 0 (by have := hr.two;omega)).antisymm (H.first.trans hc))

theorem fill (h : Terminal R) (k : Arrow R .large) : Node true R := by
  intro m w t H hr hf he
  rcases (hr.le 0 (by have := hr.two;omega)).eq_or_lt with ha|ha
  · exact close_tail h H hr hf (he rfl) ha
  exact k H hr hf he (first hr ha)

theorem free (h : Node true R) (k : Arrow R .fresh) (l : Arrow R .more) :
    Node false R := by
  intro m w t H hr hf _
  have hh := hr.two
  rcases (hr.le ((counts R).length-1) (by omega)).eq_or_lt with he|he
  · rcases hr.length.eq_or_lt with hl|hl
    · exact h H hr hf (fun _ => ⟨hl,he⟩)
    exact k H hr hf (by simp [filling]) (fresh hr H.full.full.pos hl he)
  exact l H hr hf (by simp [filling]) (longer hr he)

theorem start (k : Arrow init .fresh) : Node false init := by
  intro m w t H hr hf _
  apply k H hr hf (by simp [filling])
  apply fresh hr H.full.full.pos (show 2 < m.length from H.full.many)
  exact H.second.symm

theorem conclude (h : Node false init) (H : Atlas.Complete m w)
    (h₀ : 2 ≤ n m 0) (h₁ : n m 0 ≤ 5) (hs : n m 1 = 1)
    (ha : (w 0 1).re ≠ 2) (hb : (w 0 1).re ≠ 3) : Result m w := by
  let t := (w 0 1).re - 1
  have he : (w 0 1).re = 1+t := (add_sub_cancel ..).symm
  have ht : 0 < t := by
    have hu := H.full.radii 0 1 (by decide) h₀
    rw [H.full.first,Complex.one_re] at hu
    exact sub_pos.mpr hu
  have hn₁ : t ≠ 1 := by intro h;exact ha (by linarith)
  have hn₂ : t ≠ 2 := by intro h;exact hb (by linarith)
  exact h ⟨H,h₁,hs,ht,hn₁,hn₂⟩ (initial_prefix h₀ hs H.many)
    (initFits H.window h₀ he) (by simp)

end Cert.Mixed.Extras


end Directions.Critical
