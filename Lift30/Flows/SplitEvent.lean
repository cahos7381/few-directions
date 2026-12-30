/-
Few Directions Project. Apache-2.0.
-/
module

public import Directions.Conic.WireLevel
public import Directions.Reduction.UngarSlots
public import Lift30.Incidence.CapLine

/-!
# Breaking simultaneous collinear reversals into disjoint adjacent swaps
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Projection

open Wiring Function
variable {P : Finset ℂ} {x y z p q : ℂ} {i j B : ℕ}

/-- The only genericity assumption on the axes is injectivity of the abscissa. -/
structure Clean (P : Finset ℂ) : Prop where
  sep : Set.InjOn Complex.re (P : Set ℂ)

theorem Clean.re_ne (h : Clean P) (hx : x ∈ P) (hy : y ∈ P) (hn : x ≠ y) :
    x.re ≠ y.re := h.sep.ne hx hy hn

def prior (P : Finset ℂ) (t : ℝ) (x : ℂ) :=
  (P.filter fun z => z.re < x.re ∧ level t z = level t x).card

def rail (P : Finset ℂ) :=
  (P ×ˢ slopeSet P).sup fun e => prior P e.2 e.1

def slots (P : Finset ℂ) := 2*rail P+1

theorem slots_pos (P : Finset ℂ) : 0 < slots P := Nat.succ_pos _

theorem slots_le (h : LineBound P B) : slots P ≤ 2*B+1 := by
  suffices rail P ≤ B by unfold slots; omega
  unfold rail
  apply Finset.sup_le
  rintro ⟨x,t⟩ _
  apply h.by_diff (filter_subset _ P) (p:=x) (v:=⟨1,t⟩)
  intro z hz
  have ht : level t z = level t x := (mem_filter.mp hz).2.2
  refine ⟨z.re-x.re,?_⟩
  apply Complex.ext
  · simp
  simp only [Complex.sub_im,Complex.smul_im,smul_eq_mul]
  unfold level at ht
  linarith only [ht]

theorem prior_lt {t : ℝ} (hx : x ∈ P) (h : x.re < y.re)
    (he : level t x = level t y) : prior P t x < prior P t y := by
  apply card_lt_card
  constructor
  · intro z hz
    obtain ⟨hz,hz',he'⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hz,hz'.trans h,he'.trans he⟩
  intro hh
  exact (lt_irrefl _) (mem_filter.mp (hh (mem_filter.mpr ⟨hx,h,he⟩))).2.1

def offset (P : Finset ℂ) (x y : ℂ) :=
  prior P (slope x y) x + prior P (slope x y) y

def moment (P : Finset ℂ) (x y : ℂ) := tick P x y * slots P + offset P x y

theorem moment_symm (P : Finset ℂ) (x y : ℂ) : moment P x y = moment P y x := by
  rw [moment,moment,tick_symm,offset,offset,slope_symm,add_comm (prior _ _ _)]

structure Event (P : Finset ℂ) (i : ℕ) (p q : ℂ) : Prop where
  fst : p ∈ P
  snd : q ∈ P
  ne : p ≠ q
  at_tick : moment P p q = i

theorem Event.flip (h : Event P i p q) : Event P i q p :=
  ⟨h.snd,h.fst,h.ne.symm,(moment_symm ..).trans h.at_tick⟩

theorem Event.index (h : Event P i p q) (h' : Event P j p q) : i=j :=
  h.at_tick.symm.trans h'.at_tick

theorem Event.mem (h : Event P i p q) : slope p q ∈ slopeSet P :=
  Edge.mem (show Edge P (tick P p q) p q from ⟨h.fst,h.snd,h.ne,rfl⟩)

theorem Event.small (h : Event P i p q) : offset P p q < slots P := by
  have hl (x) (hx : x ∈ P) : prior P (slope p q) x ≤ rail P :=
    Finset.le_sup (f:=fun e : ℂ × ℝ => prior P e.2 e.1)
      (show (x,slope p q) ∈ P ×ˢ slopeSet P from mem_product.mpr ⟨hx,h.mem⟩)
  have := hl p h.fst
  have := hl q h.snd
  unfold offset slots
  omega

theorem Event.base (h : Event P i p q) : Edge P (i / slots P) p q := by
  refine ⟨h.fst,h.snd,h.ne,?_⟩
  rw [← h.at_tick,moment,mul_comm _ (slots P),Nat.mul_add_div (slots_pos P),Nat.div_eq_of_lt h.small,add_zero]

theorem Clean.level_eq (hp : Clean P) (hx : x ∈ P) (hy : y ∈ P) (hn : x ≠ y) :
    level (slope x y) x = level (slope x y) y := by
  rcases lt_or_gt_of_ne (hp.re_ne hx hy hn) with h|h
  · exact le_antisymm (le_of_not_gt (fun hh =>
      (lt_irrefl _) ((level_lt_right h).2.mp hh))) (le_of_not_gt (fun hh =>
      (lt_irrefl _) ((level_lt_right h).1.mp hh)))
  rw [slope_symm]
  exact le_antisymm (le_of_not_gt (fun hh =>
    (lt_irrefl _) ((level_lt_right h).1.mp hh))) (le_of_not_gt (fun hh =>
    (lt_irrefl _) ((level_lt_right h).2.mp hh)))

theorem Clean.unique (hp : Clean P) (h : Event P i p q) (h' : Event P i p y) :
    q = y := by
  have he := h.base.same h'.base
  have ho := h.at_tick.trans h'.at_tick.symm
  unfold moment tick offset at ho
  rw [he] at ho
  have hq := hp.level_eq h.fst h.snd h.ne
  rw [he] at hq
  have hl := hq.symm.trans (hp.level_eq h'.fst h'.snd h'.ne)
  by_contra hn
  rcases lt_or_gt_of_ne (hp.re_ne h.snd h'.snd hn) with hlt|hlt
  · have := prior_lt h.snd hlt hl
    omega
  have := prior_lt h'.snd hlt hl.symm
  omega

end Directions.BandGap.Lift.Rank.Projection
