/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Exceptional.ExtraMixRows
public import Atlas31.Exceptional.ExtraMixBoard

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! How the polynomial certificate and the signed matchings conclude one complete table. -/

namespace Cert.Mixed.Extras

variable {m r : List ℕ} {w : Window} {f : Image} {R : Table}
  {t x y : ℝ} {z u v : ℂ} {i j a b : ℕ}

/-- The two basis images are expressed in the coordinates of the target. -/
structure Match where
  root : Root
  index : ℕ
  a : Atlas.V
  b : Atlas.V

def Match.valid (R : Table) (u : Match) : Bool :=
  match Atlas.extras[u.index]? with
  | none => false
  | some q => (u.root.field == q.1) && paired u.root u.a u.b R q.2

def Result (m : List ℕ) (w : Window) : Prop :=
  Atlas.Listed Atlas.extras (Atlas.shape m w)

theorem Match.sound (u : Match) (hf : Fits w u.root.value (counts R) (points R))
    (h : u.valid R = true) : Result (counts R) w := by
  unfold Match.valid at h
  split at h
  · contradiction
  next q he =>
    obtain ⟨_,he'⟩ := List.getElem?_eq_some_iff.mp he
    obtain ⟨hd,hb⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨F,hF⟩ := paired_sound hf hb
    rw [beq_iff_eq.mp hd] at hF
    exact ⟨q,List.mem_of_getElem he',F,hF⟩

def finish (R : Table) (L : List Match) (c : Refutation) : Bool :=
  (closedProblem (counts R) (points R) (L.map (fun u => u.root.poly))).check c &&
  L.all (Match.valid R)

structure Assumptions (m : List ℕ) (w : Window) (t : ℝ) : Prop where
  full : Atlas.Complete m w
  first : n m 0 ≤ 5
  second : n m 1 = 1
  pos : 0 < t
  one : t ≠ 1
  two : t ≠ 2

def Terminal (R : Table) := ∀ {w t}, Assumptions (counts R) w t →
  Fits w t (counts R) (points R) → Result (counts R) w

theorem terminal (R : Table) (L : List Match) (c : Refutation)
    (h : finish R L c = true) : Terminal R := by
  obtain ⟨hc,he⟩ := Bool.and_eq_true_iff.mp h
  intro w t H hf
  by_cases ha : ∃ u ∈ L, t = u.root.value
  · obtain ⟨u,hu,rfl⟩ := ha
    exact u.sound hf (List.all_eq_true.mp he u hu)
  refine False.elim (Problem.refute (closed_holds H.full hf H.one H.two ?_) H.pos c hc)
  intro p hp
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hp
  exact Root.ne H.pos (fun hx => ha ⟨u,hu,hx⟩)

end Cert.Mixed.Extras


end Directions.Critical
