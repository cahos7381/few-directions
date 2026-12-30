/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.ArithmeticPoleShape

/-!
# Exact counts from the contacts and the asymmetric holes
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



namespace External
open Chord _root_.Directions.Polar
variable {p : ℂ} {V : Finset ℂ}

theorem rim_sub : A⊆rim A d₀ := by
  unfold rim
  split
  · exact subset_union_left
  exact Subset.rfl

theorem fresh_injective (hh : 0<h) (ho : ‖p‖≠1) (ha : A⊆Directions.roots h) :
    Set.InjOn (fan p) ↑(A\Fu.ends h p) := by
  intro x hx y hy e
  obtain ⟨ha',hn⟩ := mem_sdiff.mp hx
  have hr := ha ha'
  have hs := ha (mem_sdiff.mp hy).1
  by_contra hne
  have hp := Twin.secant_of_fan ho (roots_unit hh hr) (roots_unit hh hs) hne e
  exact hn (mem_filter.mpr ⟨hr,by rwa [hp.partner_eq (roots_unit hh hr) ho]⟩)

theorem fresh_count (hh : 0<h) (ho : ‖p‖≠1) (ha : A⊆Directions.roots h) :
    (Directions.layer h (-1) ∪ A.image (fan p)).card + (A∩Fu.ends h p).card=h+A.card := by
  let old := Directions.layer h (-1)
  have he : A.image (fan p)\old=(A\Fu.ends h p).image (fan p) := by
    ext u
    constructor
    · intro hu
      obtain ⟨hu,hn⟩ := mem_sdiff.mp hu
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
      exact mem_image_of_mem _ (mem_sdiff.mpr ⟨hx,mt (old_iff hh (ha hx)).mpr hn⟩)
    intro hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨ha',hn⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨mem_image_of_mem _ ha',mt (old_iff hh (ha ha')).mp hn⟩
  have hc := card_sdiff_add_card_inter (A.image (fan p)) old
  rw [he,card_image_of_injOn (fresh_injective hh ho ha)] at hc
  have hl : old.card=h := by
    rw [show old=Directions.layer h (-1) from rfl,Directions.layer,
      card_image_of_injective _ (mul_right_injective₀ (show (-1:ℂ)≠0 by norm_num)),card_roots hh]
  have hu := card_union_add_card_inter old (A.image (fan p))
  rw [inter_comm] at hu
  have := card_sdiff_add_card_inter A (Fu.ends h p)
  change (old ∪ A.image (fan p)).card + (A∩Fu.ends h p).card=h+A.card
  omega

namespace Shape
variable (o : Shape h A p d₀)
include o

theorem codes_card :
    (codes (cloud A p d₀)).card=
      (Directions.layer h (-1) ∪ (rim A d₀).image (fan p)).card + extra h p d₀ := by
  cases d₀
  · simp [cloud,rim,extra,codes_insert o.left,o.regular.dirs]
  have hg : General (insert (-p) (insert p A)) := o.general
  have ha := (o.back rfl).2.2
  have hb : ∀ x∈A, fan p x≠code p :=
    fun _ hx => axis_distinct hg (mem_insert_of_mem (mem_insert_self ..)) (mem_insert_self ..)
      o.nonzero (mem_insert_of_mem (mem_insert_of_mem hx)) (o.unit _ hx) o.off
  have hc : code p∉(rim A true).image (fan p) := by
    intro hx
    obtain ⟨x,hx,e⟩ := mem_image.mp hx
    rcases mem_union.mp hx with h|h
    · exact hb _ h e
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    rw [Filling.neg_fan] at e
    exact ha _ hy e
  have he : codes (cloud A p true) =
      insert (code p) (Directions.layer h (-1) ∪ (rim A true).image (fan p)) := by
    simp only [cloud,rim,ite_true,codes_insert o.right,codes_insert o.left,
      o.regular.dirs,image_union,image_insert,image_image,Function.comp_def,Filling.neg_fan,
      back_axis o.nonzero]
    ext y
    simp only [mem_union,mem_insert]
    tauto
  rw [he,extra]
  by_cases he' : code p ∈ Directions.layer h (-1)
  · rw [insert_eq_of_mem (mem_union_left _ he')]
    simp [he']
  rw [card_insert_of_notMem (fun hx => (mem_union.mp hx).elim he' hc)]
  simp [he']

theorem count :
    (codes (cloud A p d₀)).card + (rim A d₀∩Fu.ends h p).card =
      h+(rim A d₀).card+extra h p d₀ := by
  rw [o.codes_card,add_right_comm,fresh_count o.pos o.off o.rim_roots]

theorem holes (he : (codes (cloud A p d₀)).card+s=2*(cloud A p d₀).card) :
    (Directions.roots h \ A).card+s+extra h p d₀≤(if d₀ then 10 else 9) := by
  have hc := o.count
  have hj := o.card
  have ht := o.old_count
  have hi := card_le_card (show A\Fu.ends h p ⊆ rim A d₀\Fu.ends h p from
    sdiff_subset_sdiff rim_sub Subset.rfl)
  have := card_sdiff_add_card_inter A (Fu.ends h p)
  have := card_sdiff_add_card_inter (rim A d₀) (Fu.ends h p)
  have hh := card_sdiff_add_card_eq_card o.sub
  rw [card_roots o.pos] at hh
  split_ifs at * <;> omega

end Shape

end External

end Directions.BandGap.Lift.Drop.Gram.Window
