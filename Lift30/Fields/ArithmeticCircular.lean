/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.ArithmeticPacket

/-!
# The circular inverse theorem without any degree or period hypothesis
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



namespace Compression

open Real (pi)
variable {ψ : ℂ → ℝ}

theorem Twisting.undo_packet (o : Twisting P ψ j f) (H : Packed (lifted P ψ f) b w h k) :
    ∃ a g, Packet P a g h k := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp H.first
  obtain ⟨g,δ,D⟩ := o.step H.stride
  have hd : δ≠0 := by
    intro hδ
    have he : φ w=φ 1 := by rw [D.factor,hδ,char_zero o.char,mul_one,D.phase,phase_one]
    obtain ⟨t,ht,hq⟩ := (phase_eq H.frame.step norm_one).mp he
    exact H.frame.infinite t ht (hq.trans (one_pow t))
  have hs : k*h+P.card≤(codes P).card+2 := by
    have hh := H.size
    rw [prod_card,o.size] at hh
    exact hh.trans (Nat.add_le_add_right o.counts _)
  have hk : k≤(codes P).card+2 :=
    (Nat.le_mul_of_pos_right k H.frame.pos).trans ((Nat.le_add_right _ _).trans hs)
  have hr := fun z hz => o.undo_root (z:=z) H.frame.pos hz (H.roots hz)
  obtain ⟨u,hu,hh⟩ := H.last
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  obtain ⟨he,hl⟩ := o.undo_point ha hx D H.frame.pos hk hh
  have hδ : |(k:ℝ)*δ|<pi := by
    have hb := o.toShort.diff hx ha
    rwa [he,add_sub_cancel_left] at hb
  refine ⟨a,g,⟨o.unit _ ha,D.unit,H.frame.pos,by have := H.frame.width;omega,
    fun _ hi _ hl => separated_arc D.unit H.frame.pos (fun z hz => (hr z hz).2) D.osc hd hδ hi hl⟩,
    ?_,ha,⟨_,hx,hl⟩,D.member,fun _ hz => (hr _ hz).1,hs⟩
  intro y hy
  obtain ⟨i,hi,he⟩ := mem_stack.mp (H.sub (mem_image_of_mem _ hy))
  exact mem_stack.mpr ⟨i,hi,(o.undo_point ha hy D H.frame.pos (by omega) he).2⟩

variable {C : ℕ}

theorem Sufficient.circular (hC : Sufficient C) (hu : UnitSet P) (hn : 500≤P.card)
    (hm : (codes P).card≤2*P.card) :
    Small P C ∨ (∃ h, Triple P h) ∨ (∃ a g h k, Packet P a g h k) := by
  by_cases hs : Corona.classes P≤1
  · rcases hC.lift_or_small hu (card_pos.mp (by omega)) (by omega) hs with e|⟨ψ,j,f,o⟩
    · exact .inl e
    have hn' : 500≤(lifted P ψ f).card := by rwa [o.size]
    have hm' : (codes (lifted P ψ f)).card≤2*(lifted P ψ f).card :=
      o.counts.trans (by rwa [o.size])
    rcases multi o.all_unit o.many hn' hm' with ⟨b,w,h,k,H⟩|⟨h,H⟩
    · obtain ⟨a,g,p⟩ := o.undo_packet H
      exact .inr (.inr ⟨a,g,h,k,p⟩)
    exact .inr (.inl ⟨h,o.undo_three H hm⟩)
  rcases multi hu (by omega) hn hm with ⟨a,g,h,k,H⟩|e
  · exact .inr (.inr ⟨_,_,_,_,H.packet⟩)
  exact .inr (.inl e)

/-- A short cyclic orbit, a full triple with six distinct product cosets,
or a proper packet whose omitted addresses are linearly controlled by the layer order. -/
theorem circular : ∃ C : ℕ, 1≤C ∧ ∀ P : Finset ℂ, UnitSet P → 500≤P.card →
    (codes P).card≤2*P.card →
      Small P C ∨ (∃ h, Triple P h) ∨ (∃ a g h k, Packet P a g h k) := by
  obtain ⟨C,hC⟩ := sufficient
  exact ⟨C,hC.1,fun _ => hC.circular⟩

end Compression

end Directions.BandGap.Lift.Drop.Gram.Window
