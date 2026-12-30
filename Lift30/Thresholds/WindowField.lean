/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.WindowNormalize

/-!
# An explicit inverse theorem through direction ratio five halves
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram.Window

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}

open Turn.Shapes Three

variable {α β γ δ : ℝ} {M L H J : Finset ℂ}
variable {S T₀ : Finset ℝ} {f : ℝ → ℂ} {d₀ : Bool}
local notation "φ" => Corona.phase


/-- Every occupied rational-angle class has at most t elements. -/
def FibreBound (P : Finset ℂ) (t : ℕ) : Prop := ∀ v : ℝ, (cell P v).card≤t

theorem fibre_bound (hu : UnitSet P) (hp : Over K P) (hb : OrderBound K t) :
    FibreBound P t := by
  intro v
  have hs : cell P v⊆P := filter_subset ..
  by_cases hn : 5≤(cell P v).card
  · refine pure_small (fun _ hy => hu _ (hs hy)) (hp.mono hs) hn ?_ hb
    apply card_le_one_iff.mpr
    intro y z hy hz
    obtain ⟨u,hu',rfl⟩ := mem_image.mp hy
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    exact (mem_cell.mp hu').2.trans (mem_cell.mp hw).2.symm
  have := hb.six
  omega

theorem FibreBound.span (hb : FibreBound P t) (hu : UnitSet P) (hn : t<P.card) :
    ∃ a b, Span P a b := by
  have h := card_pos.mp (show 0<P.card by omega)
  obtain ⟨a,ha,hl⟩ := P.exists_min_image φ h
  obtain ⟨b,hb',hr⟩ := P.exists_max_image φ h
  refine ⟨a,b,hu,ha,hb',?_,fun x hx => ⟨hl _ hx,hr _ hx⟩⟩
  by_contra! hne
  have hs : P⊆cell P (φ a) := fun _ hx =>
    mem_cell.mpr ⟨hx,le_antisymm ((hr _ hx).trans hne) (hl _ hx)⟩
  exact hn.not_ge ((card_le_card hs).trans (hb _))

theorem FibreBound.pack (hb : FibreBound P t) (hu : UnitSet P)
    (hm : 2*(codes P).card + 3*t + 14 ≤ 5*P.card) :
    ∃ a w h k, Packed P a w h k := by
  have hn : 3≤P.card := by omega
  have hl := Jet.lower hu.general hn
  rw [card_lines] at hl
  obtain ⟨a,b,h⟩ := hb.span hu (by omega)
  exact ⟨a,h.pack (by have := hb (φ b);omega)⟩

theorem FibreBound.centre (hb : FibreBound P t) (hu : UnitSet P)
    (ha : AntipodeFree P) :
    5*P.card < 2*(codes (insert 0 P)).card + 3*t + 14 := by
  by_contra! h
  have hl := halo_lb ha
  rw [halo_count hu] at hl
  obtain ⟨a,b,hs⟩ := hb.span hu (by omega)
  have := hs.centre ha
  have := hb (φ b)
  omega

theorem elliptic (hu : UnitSet P) (hp : Over K P) (hb : OrderBound K t)
    (hm : 2*(codes P).card + 3*t + 14 ≤ 5*P.card) :
    ∃ a w h k, Packed P a w h k ∧ Compatible K h w ∧ h ≤ t ∧
      (stack a w h (k+1) \ P).card + 2*P.card ≤ (codes P).card + h + 2 := by
  obtain ⟨a,w,h,k,o⟩ := (fibre_bound hu hp hb).pack hu hm
  have hc := o.compatible hp (by have := hb.six;omega)
  exact ⟨_,_,_,_,o,hc,hc.bound hb,o.omissions⟩

theorem centred (hu : UnitSet P) (hp : Over K P) (hb : OrderBound K t)
    (ha : AntipodeFree P) :
    5*P.card < 2*(codes (insert 0 P)).card + 3*t + 14 :=
  (fibre_bound hu hp hb).centre hu ha

/-- At the second deficit every possible omission is charged to the
order of a single layer. -/
theorem two (hu : UnitSet P) (hp : Over K P) (hb : OrderBound K t)
    (hn : 3*t+10 ≤ P.card) (hm : (codes P).card+2 ≤ 2*P.card) :
    ∃ a w h k, Packed P a w h k ∧ Compatible K h w ∧ h≤t ∧
      (stack a w h (k+1) \ P).card ≤ h := by
  obtain ⟨a,w,h,k,o,hc,ht,hd⟩ := elliptic hu hp hb (by omega)
  exact ⟨a,w,h,k,o,hc,ht,by omega⟩

end Directions.BandGap.Lift.Drop.Gram.Window
