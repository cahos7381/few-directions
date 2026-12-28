module

public import Directions.NearMinimum.LevelRowsBuild

/-!
# All point sets and exact record counts on a constant interval
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews

open Views Views.Spread Observers LinearBound CompleteViews Corners
open scoped Classical

variable {P A B X Y S E U W : Finset ℂ} {a b : Tri} {x y z p q u v : ℂ}
    {I J M : Finset ℕ} {T : ℕ → Tri} {i j n m r D H L N Q C k t s d g l : ℕ}
    {f : ℂ → Prop} {F : PlaneMap} {e e' : ℕ × ℂ}
    {R R' : Finset Color}

variable {G : Type*} [CommGroup G] {α β γ δ : G}

open Board

def exactCost (P : Finset ℂ) (r K : ℕ) :=
  ∃ I T, Config P I T ∧ I.card=r ∧ (data P I T).card=K

variable {K : ℕ}

theorem exactCost.move (h : exactCost P r K) (F : PlaneMap) : exactCost (P.image F) r K := by
  obtain ⟨I,T,cfg,hr,hc⟩ := h
  refine ⟨I,transform F T,cfg.move F,hr,?_⟩
  rwa [size,color_move,←size]

theorem flat_form (cfg : Config P I T) (hd : 0<d) (hn : gapThreshold (d+1)<P.card)
    (hr : I.card=d*P.card) (hc : (data P I T).card+4 ≤ (d+1)*P.card) :
    ∃ (F : PlaneMap) (hu : ∀ x ∈ P.image F, ‖x‖=1),
      Flat (P.image F) I (transform F T) d ∧
      Table (points (Duo.circle hu)) d (data P I T).card := by
  obtain ⟨hn,hq⟩ := max_lt_iff.mp hn
  have ha : P.card ≤ 1*I.card := by rw [one_mul,hr];exact Nat.le_mul_of_pos_left _ hd
  obtain ⟨F,g⟩ := cfg.whole (Nat.succ_pos d) (by decide : 0<1) ha
    hr.ge (by omega : (data P I T).card ≤ (d+1)*P.card)
    (lt_of_le_of_lt (le_max_left ..) hn)
  have he := card_image_of_injective P F.injective
  have hh : Flat (P.image F) I (transform F T) d :=
    ⟨by rwa [he],hd,by rwa [he],by rwa [color_move,←size,he]⟩
  obtain ⟨f,hf,hx,_⟩ := g.standard
  rcases hf with rfl|rfl|rfl
  · refine ⟨F,hx,hh,?_⟩
    have ht := table_of_flat g.cfg (Duo.circle hx) square_bound_units hh
    rwa [color_move,←size] at ht
  · have ht := (flat_choices g.cfg (Duo.para hx) square_add hh).1
    have := periods_add (stabilizer_group (hh.points_pos (Duo.para hx)))
    omega
  have ht := (flat_choices g.cfg (Duo.hyper hx) square_real hh).1
  have := periods_real (stabilizer_group (hh.points_pos (Duo.hyper hx)))
  omega

theorem flat_iff (hd : 0<d) (hn : gapThreshold (d+1)<P.card)
    (hc : K+4 ≤ (d+1)*P.card) :
    exactCost P (d*P.card) K ↔
      ∃ (F : PlaneMap) (hu : ∀ x ∈ P.image F, ‖x‖=1),
        Table (points (Duo.circle hu)) d K := by
  constructor
  · rintro ⟨I,T,cfg,hr,rfl⟩
    obtain ⟨F,hu,_,ht⟩ := flat_form cfg hd hn hr hc
    exact ⟨F,hu,ht⟩
  rintro ⟨F,hu,ht⟩
  have hg : Standard (fun z => ‖z‖=1) := Or.inl rfl
  have he := card_image_of_injective P F.injective
  have hp := (max_lt_iff.mp hn).2
  have ht' : exactCost (P.image F) (d*(P.image F).card) K :=
    from_table _ (hg.general hu) (by omega) ht
  rw [he] at ht'
  simpa only [image_affine_symm] using ht'.move F.symm

end CompleteViews

end Directions
