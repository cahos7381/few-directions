/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.DyadicMoving
public import Toric31.Coordinates.ToricCartesian

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Transfer

namespace Dyadic

open Fibres Levels Label
open scoped Topology
variable {d n k s : ℕ} {x : Fin (d+1) → ℂ}

variable {P : Plan d n}

variable {m : ℕ} {T : Finset Point}

open RealModel
variable {V : Finset (ℝ × ℝ)}

def Grid (V : Finset (ℝ × ℝ)) :=
  ∀ u∈V, (u.1=0 ∨ ∃ a : ℕ,u.1=2^a) ∧ ∃ b : ℕ,u.2=2^b

theorem grid_iff : Grid V ↔ Binary (liftTemplate V) := by
  constructor
  · intro h w hw
    obtain ⟨w,hw',rfl⟩ := mem_image.mp hw
    obtain ⟨hx,b,hb⟩ := h w hw'
    unfold liftPoint
    dsimp only
    refine ⟨?_,b,by exact_mod_cast hb⟩
    rcases hx with hx|⟨a,ha⟩
    · exact Or.inl (by exact_mod_cast hx)
    exact Or.inr ⟨a,by exact_mod_cast ha⟩
  intro h w hw
  obtain ⟨hx,b,hb⟩ := h _ (mem_image_of_mem liftPoint hw)
  unfold liftPoint at hx hb
  dsimp only at hx hb
  refine ⟨?_,b,by exact_mod_cast hb⟩
  rcases hx with hx|⟨a,ha⟩
  · exact Or.inl (by exact_mod_cast hx)
  exact Or.inr ⟨a,by exact_mod_cast ha⟩

def Eligible (d s : ℕ) (V : Finset (ℝ × ℝ)) :=
  Grid V ∧ V.card=s+1 ∧ (V.image Prod.snd).card=d+1 ∧ Cartesian.Raised V

theorem Sample.realize (ht : Sample d s T) :
    ∃ V : Finset (ℝ × ℝ), Eligible d s V ∧ liftTemplate V=T := by
  obtain ⟨V,rfl⟩ := Free.cartesian_lift ht.1.real
  obtain ⟨h,hc,hh,ha⟩ := ht
  rw [lift_card] at hc
  rw [Free.lift_heights] at hh
  exact ⟨V,⟨grid_iff.mpr h,hc,hh,Cartesian.raised_iff.mpr ⟨h.pos,ha⟩⟩,rfl⟩

theorem moving_real (hd : 1≤d) (hs : 2≤s) (hh : d≤s) :
    ∃ V : ℕ → Finset (ℝ × ℝ), (∀ k, Eligible d s (V k)) ∧
      ∀ mark : ℕ → Bool,
        Tendsto (fun k : ℕ => Cartesian.scaleExcess (V k) d mark k) atTop (𝓝 (↑(s-1:ℕ):ℝ)) := by
  obtain ⟨U,hu,hl⟩ := moving hd hs hh
  choose V hv he using fun k => (hu k).1.realize
  refine ⟨V,hv,fun mark => ?_⟩
  simp_rw [Cartesian.scaleExcess,Cartesian.least_eq,he]
  rw [←Cartesian.norm_cost hd (s-1)]
  exact (hl mark).const_mul _

theorem fixed_real (hd : 1≤d) (h : Grid V) (mark : ℕ → Bool) :
    Tendsto (Cartesian.scaleExcess V d mark) atTop (𝓝 0) := by
  simpa only [Nat.cast_zero] using (Cartesian.normalized_limit (V:=V) hd).mpr
    ((grid_iff.mp h).fixed hd) mark


end Dyadic

end Transfer

end ComplexGap

end Directions.Critical
