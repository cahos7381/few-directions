/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.ArithmeticWindowEdges

/-!
# Maps from finite addresses to actual conic points and directions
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


variable {M₀ M₁ : Mask} {p v b₀ : Address} {e L₀ : ℕ}

structure Chart (h k : ℕ) (point label : Address → ℂ) : Prop where
  pos : 0<h
  points : Set.InjOn point (board h k)
  labels : Set.InjOn label (board h (2*k))
  link : ∀ p∈board h k, ∀ v∈board h k, p≠v → code (point p-point v)=label (combine p v)

variable {pt lab : Address → ℂ}

def pullback (P : Finset ℂ) (h k : ℕ) (pt : Address → ℂ) : Mask :=
  (board h k).filter (fun p => pt p∈P)

theorem pullback_sub : pullback P h k pt⊆board h k := filter_subset ..

theorem pullback_image (hs : P⊆(board h k).image pt) : (pullback P h k pt).image pt=P := by
  ext x
  constructor
  · intro hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hp).2
  intro hx
  obtain ⟨p,hp,rfl⟩ := mem_image.mp (hs hx)
  exact mem_image_of_mem _ (mem_filter.mpr ⟨hp,hx⟩)

namespace Chart
variable (o : Chart h k pt lab) (hs : M₀⊆board h k)
include o hs

theorem card : (M₀.image pt).card=M₀.card :=
  card_image_of_injOn (o.points.mono hs)

theorem image : codes (M₀.image pt)=(labelsOf M₀).image lab := by
  ext z
  constructor
  · intro hz
    obtain ⟨x,hx,y,hy,hne,rfl⟩ := mem_codes.mp hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    have hn : p≠v := fun h => hne (congrArg _ h)
    exact mem_image.mpr ⟨_,labels_mem.mpr ⟨_,hp,_,hv,hn,rfl⟩,(o.link _ (hs hp) _ (hs hv) hn).symm⟩
  intro hz
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
  obtain ⟨v,hv,b,hb,hn,rfl⟩ := labels_mem.mp hp
  rw [←o.link _ (hs hv) _ (hs hb) hn]
  exact code_sub_mem (mem_image_of_mem _ hv) (mem_image_of_mem _ hb)
    (fun e => hn (o.points (hs hv) (hs hb) e))

theorem count : (codes (M₀.image pt)).card=(labelsOf M₀).card := by
  rw [o.image hs]
  exact card_image_of_injOn (o.labels.mono (labels_board o.pos hs))

end Chart

def ellipsePt (a w : ℂ) (p : Address) := a*w^p.1*p.2
def ellipseLab (a w : ℂ) (p : Address) := -(ellipsePt (a^2) w p)

theorem ellipse_mem (hp : p∈board h k) :
    ellipsePt a w p∈Directions.layer h (a*w^p.1) :=
  mem_image_of_mem _ (board_mem.mp hp).2

theorem ellipse_image : (board h k).image (ellipsePt a w) = stack a w h (k+1) := by
  ext x
  constructor
  · intro hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact mem_stack.mpr ⟨_,Nat.lt_succ_of_le (board_mem.mp hp).1,ellipse_mem hp⟩
  intro hx
  obtain ⟨i,hi,hx⟩ := mem_stack.mp hx
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  exact mem_image.mpr ⟨(i,z),board_mem.mpr ⟨Nat.le_of_lt_succ hi,hz⟩,rfl⟩

theorem ellipse_inj (hf : Corona.Frame a w h t) : Set.InjOn (ellipsePt a w) (board h k) := by
  intro p hp v hv he
  have hi := hf.coord_phase (ellipse_mem (a:=a) (w:=w) hp)
  rw [he,hf.coord_phase (ellipse_mem hv)] at hi
  have h₁ := hf.coord_inj hi.symm
  unfold ellipsePt at he
  rw [h₁] at he
  exact Prod.ext h₁ (mul_left_cancel₀ (unit_ne (hf.coord_unit _)) he)

theorem ellipse_chart (hf : Corona.Frame a w h (k+1)) :
    Chart h k (ellipsePt a w) (ellipseLab a w) := by
  have hu : ∀ p∈board h k, ‖ellipsePt a w p‖=1 :=
    fun _ hp => layer_unit hf.pos (hf.coord_unit _) (ellipse_mem hp)
  have hi := ellipse_inj (k:=k) hf
  refine ⟨hf.pos,hi,fun _ hp _ hv he => ellipse_inj hf.square hp hv (neg_injective he),?_⟩
  intro p hp v hv hn
  rw [code_chord (hu _ hp) (hu _ hv) (fun h => hn (hi hp hv h))]
  simp only [ellipseLab,ellipsePt,combine,pow_add]
  ring

end Directions.BandGap.Lift.Drop.Gram.Window
