/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.TwoLines.TwoChart

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Complex

variable {P Q R : Finset ℂ} {o o' a b x y z : ℂ} {F G : PlaneMap}

namespace TwoLine

variable {X Y Z L M : Finset ℂ} {p q u v w : ℂ} {A B D E H R' : Finset ℝ} {r s i j k m n : ℕ} {t a' b' c d e : ℝ}

theorem supported_apex (A : Finset ℝ) : Supported (apex A) := by
  refine ⟨{I},layer 0 A,by rw [singleton_union];rfl,?_,flat (t:=0) (fun _ h => (mem_layer.mp h).2)⟩
  rw [coe_singleton]
  exact collinear_singleton ..

theorem supported_strips (A B : Finset ℝ) : Supported (strips A B) :=
  ⟨layer 0 A,layer 1 B,rfl,flat (t:=0) (fun _ h => (mem_layer.mp h).2),
    flat (t:=1) (fun _ h => (mem_layer.mp h).2)⟩

theorem supported_axes (A B : Finset ℝ) (hz : Z⊆{(0:ℂ)}) : Supported (axes A B Z) := by
  refine ⟨layer 0 A,post B ∪ Z,by rw [←union_assoc];rfl,
    flat (t:=0) (fun _ h => (mem_layer.mp h).2),vertical (t:=0) ?_⟩
  intro p hp
  rcases mem_union.mp hp with h|h
  · exact (mem_post.mp h).2
  rw [mem_singleton.mp (hz h)];rfl

theorem image_even (P : Finset ℂ) (F : PlaneMap) :
    EvenCritical (P.image F) ↔ EvenCritical P :=
  ⟨fun h => by simpa only [image_affine_symm] using h.image F.symm,fun h => h.image F⟩

theorem image_complete (P : Finset ℂ) (F : PlaneMap) :
    (∃ a, Completion (P.image F) a) ↔ ∃ a, Completion P a := by
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨F.symm a,by simpa only [image_affine_symm] using ha.image F.symm⟩
  rintro ⟨a,ha⟩
  exact ⟨F a,ha.image F⟩

theorem image_support (P : Finset ℂ) (F : PlaneMap) :
    Supported (P.image F) ↔ Supported P :=
  ⟨fun h => by simpa only [image_affine_symm] using h.image F.symm,fun h => h.image F⟩

/-- All two-line obstructions, in suitable coordinates. -/
def Obstruction (P : Finset ℂ) : Prop :=
  (∃ A, 2≤A.card ∧ Odd A.card ∧ (¬∃ c : ℝ, ∀ t∈A, c-t∈A) ∧ P=apex A) ∨
  (∃ A B d, 2≤A.card ∧ 2≤B.card ∧ A.card≠B.card ∧ Even (A.card+B.card) ∧
    0<d ∧ AP A d ∧ AP B d ∧ P=strips A B) ∨
  (∃ A B, Proper A B ∧ Odd (A.card+B.card) ∧ ¬paired A ∧ ¬paired B ∧
    (∃ q, 1 < |q| ∧ GP A q ∧ GP B q) ∧ P=axes A B {0})

theorem Obstruction.sound (h : Obstruction P) :
    EvenCritical P ∧ Supported P ∧ ¬(∃ a, Completion P a) := by
  rcases h with ⟨A,ha,hn,hu,rfl⟩|⟨A,B,d,ha,hb,he,hn,hd,hx,hy,rfl⟩|⟨A,B,h,hn,ha,hb,hg,rfl⟩
  · exact ⟨apex_even ha hn,supported_apex _,mt (apex_completion_iff ha hn).mp hu⟩
  · have hc := (strips_critical_iff ha hb).mpr ⟨hn,d,hd,hx,hy⟩
    exact ⟨hc,supported_strips ..,mt (strips_completion_iff ha hb hc).mp he⟩
  obtain ⟨hc,hu⟩ := (h.axes_impossible_iff (Subset.refl _)).mpr ⟨rfl,hn,ha,hb,hg⟩
  exact ⟨hc,supported_axes _ _ (Subset.refl _),hu⟩

theorem model_obstruction (h : Model P) (hc : EvenCritical P) (hu : ¬∃ a, Completion P a) :
    Obstruction P := by
  rcases h with ⟨A,ha,rfl⟩|⟨A,B,ha,hb,rfl⟩|⟨A,B,Z,h,hz,rfl⟩
  · have hn : Odd A.card := by
      have he := hc.even
      rw [card_apex] at he
      obtain ⟨k,hk⟩ := he
      exact ⟨k-1,by omega⟩
    exact Or.inl ⟨A,ha,hn,mt (apex_completion_iff ha hn).mpr hu,rfl⟩
  · obtain ⟨hn,d,hd,hx,hy⟩ := (strips_critical_iff ha hb).mp hc
    exact Or.inr (Or.inl ⟨A,B,d,ha,hb,mt (strips_completion_iff ha hb hc).mpr hu,
      hn,hd,hx,hy,rfl⟩)
  obtain ⟨rfl,hn,ha,hb,hg⟩ := (h.axes_impossible_iff hz).mp ⟨hc,hu⟩
  exact Or.inr (Or.inr ⟨A,B,h,hn,ha,hb,hg,rfl⟩)

theorem two_line_obstructions :
    EvenCritical P ∧ Supported P ∧ ¬(∃ a, Completion P a) ↔
    ∃ F : PlaneMap, Obstruction (P.image F) := by
  constructor
  · rintro ⟨hc,hs,hu⟩
    obtain ⟨F,hf⟩ := models hc.noncol hs
    exact ⟨F,model_obstruction hf (hc.image F) (mt (image_complete P F).mp hu)⟩
  rintro ⟨F,h⟩
  have hh := h.sound
  rwa [image_even,image_support,image_complete] at hh


end TwoLine


end Directions.Critical
