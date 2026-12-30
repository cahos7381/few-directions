/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.LiftCount

/-!
# From chords of a lift to the four-point estimate

The three coordinates are arbitrary functions of the genuine points.
Only the six chords of each counted configuration must be read.
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical

namespace Directions.BandGap.Lift
open _root_.Directions.ST

structure Coordinates where
  v : ℂ → ℝ
  u : ℂ → ℝ
  z : ℂ → ℝ

variable {P D : Finset ℂ} {G : ℂ → Finset ℂ} {B k K m H : ℕ}
  {x u y z p q r b : ℂ} {C : Coordinates}

structure Chord (C : Coordinates) (x y p : ℂ) : Prop where
  apart : C.v y ≠ C.v x
  time : C.u y - C.u x = p.re * (C.v y - C.v x)
  mark : C.z y - C.z x = p.im * (C.v y - C.v x)

def height (C : Coordinates) (l x : ℂ) : ℝ :=
  l.re*C.u x - l.im*C.v x - C.z x

theorem Chord.hit_iff (h : Chord C x y p) (l : ℂ) :
    Hit l p ↔ height C l y = height C l x := by
  have he : height C l y - height C l x = (ST.val l p.re - p.im) * (C.v y - C.v x) := by
    unfold height ST.val
    linear_combination l.re * h.time - h.mark
  rw [← sub_eq_zero, he, mul_eq_zero, or_iff_left (sub_ne_zero.mpr h.apart), sub_eq_zero]
  exact Iff.rfl

theorem Chord.triangle (h : Chord C x u p) (g : Chord C x z q) (e : Chord C u z b)
    (hn : p.re ≠ q.re) : Hit (through p q) b := by
  apply (e.hit_iff _).mpr
  exact ((g.hit_iff _).mp (through_right hn)).trans
    ((h.hit_iff _).mp (through_left ..)).symm

structure Edge (C : Coordinates) (D : Finset ℂ) (G : ℂ → Finset ℂ) (x y p : ℂ) : Prop
    extends Chord C x y p where
  mem : p ∈ D
  read : code (y-x) ∈ G p

def Clean (D : Finset ℂ) (H : ℕ) (p q : ℂ) : Prop :=
  p.re ≠ q.re ∧ (link D p q).card ≤ H

def Configuration (C : Coordinates) (P D : Finset ℂ) (G : ℂ → Finset ℂ)
    (H : ℕ) (w : Quad) : Prop :=
  let x := w.1
  let u := w.2.1
  let y := w.2.2.1
  let z := w.2.2.2
  Sift.Frame P x u y z ∧ ∃ p q r a b d : ℂ,
    Edge C D G x u p ∧ Edge C D G x z q ∧ Edge C D G x y r ∧
    Edge C D G u z a ∧ Edge C D G y z b ∧ Edge C D G u y d ∧
    Clean D H p q ∧ Clean D H q r ∧ Clean D H p r

def Nonflat (v : Quad) : Prop :=
  ¬Collinear ℝ ({v.1,v.2.2.1,v.2.2.2} : Set ℂ) ∧
    ¬Collinear ℝ ({v.2.1,v.2.2.1,v.2.2.2} : Set ℂ)

theorem Configuration.record {w : Quad} (h : Configuration C P D G H w) (hn : Nonflat w) :
    Recorded P D G H w := by
  obtain ⟨x,u,y,z⟩ := w
  obtain ⟨hf,p,q,r,a,b,d,hp,hq,hr,ha,hb,hd,ha',hb',hd'⟩ := h
  refine ⟨⟨hf,hn⟩,p,hp.mem,q,hq.mem,r,hr.mem,hp.read,hq.read,hr.read,?_,?_,?_⟩
  · exact ⟨ha'.1,ha'.2,a,mem_filter.mpr ⟨ha.mem,
      hp.toChord.triangle hq.toChord ha.toChord ha'.1⟩,ha.read⟩
  · refine ⟨hb'.1,hb'.2,b,mem_filter.mpr ⟨hb.mem,?_⟩,hb.read⟩
    apply (hb.toChord.hit_iff _).mpr
    exact ((hq.toChord.hit_iff _).mp (through_left ..)).trans
      ((hr.toChord.hit_iff _).mp (through_right hb'.1)).symm
  exact ⟨hd'.1,hd'.2,d,mem_filter.mpr ⟨hd.mem,
    hp.toChord.triangle hr.toChord hd.toChord hd'.1⟩,hd.read⟩

theorem configuration_bound (hp : LineBound P B) (hg : ∀ d ∈ D, (G d).card ≤ B)
    (hd : D.card ≤ m*P.card) (hn : LineBound.viewLimit B K (m*(B^2*(k*B)^3)) ≤ P.card) (hk : 0 < k)
    {A : Finset Quad} (ha : ∀ w ∈ A, Configuration C P D G H w) :
    k*K*(A.filter Nonflat).card ≤
      k*((D.card*B^2)^2 * P.card^2) + 3*K*((8*k*H*D.card + 1152*D.card^2)*(P.card^2*B^4)) := by
  have hs : A.filter Nonflat ⊆ catalogue P D G B k H :=
    fun w hw => recorded_sub hp _ _ ((ha w (mem_filter.mp hw).1).record (mem_filter.mp hw).2)
  exact (Nat.mul_le_mul_left _ (card_le_card hs)).trans (catalogue_bound hp hg hd hn hk H)

/-- A flat triangle costs one free point, even without using the labels. -/
theorem configuration_flat (hp : LineBound P B)
    {A : Finset Quad} (ha : ∀ w ∈ A, Configuration C P D G H w) :
    (A.filter fun w => ¬Nonflat w).card ≤ 2*B*P.card^3 := by
  let f : Quad → ℂ × ℂ × ℂ := fun w => (w.1,w.2.1,w.2.2.1)
  let g : Quad → ℂ := fun w => w.2.2.2
  rw [show P.card^3 = (P ×ˢ P ×ˢ P).card by simp [card_product];ring]
  apply card_le_mul_card_image_of_maps_to (f:=f)
  · intro w hw
    have he := (ha w (mem_filter.mp hw).1).1
    exact mem_product.mpr ⟨he.left,mem_product.mpr ⟨he.move,he.right⟩⟩
  rintro ⟨x,u,y⟩ _
  let T := (A.filter fun w => ¬Nonflat w).filter fun w => f w = (x,u,y)
  have hi : Set.InjOn g (↑T : Set Quad) := by
    rintro ⟨p,q,r,b⟩ hw ⟨p',q',r',b'⟩ hw' he
    have ht := (mem_filter.mp hw).2.trans (mem_filter.mp hw').2.symm
    simp only [f,Prod.mk.injEq] at ht
    exact Prod.ext ht.1 (Prod.ext ht.2.1 (Prod.ext ht.2.2 he))
  change T.card ≤ 2*B
  by_cases ht : T.Nonempty
  · obtain ⟨w,hw⟩ := ht
    obtain ⟨hw',he⟩ := mem_filter.mp hw
    have hf := (ha w (mem_filter.mp hw').1).1
    simp only [f,Prod.mk.injEq] at he
    have hxy : x ≠ y := by rw [← he.1,← he.2.2];exact hf.xy
    have huy : u ≠ y := by rw [← he.2.1,← he.2.2];exact hf.uy
    rw [← card_image_of_injOn hi,two_mul]
    refine le_trans (card_le_card ?_) ((card_union_le _ _).trans
      (Nat.add_le_add (hp.triple_count hxy) (hp.triple_count huy)))
    intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    obtain ⟨hv',he'⟩ := mem_filter.mp hv
    obtain ⟨hv'',hn⟩ := mem_filter.mp hv'
    have hg := (ha v hv'').1.extra
    simp only [f,Prod.mk.injEq] at he'
    rw [← he'.1,← he'.2.1,← he'.2.2]
    by_cases hx : Collinear ℝ ({v.1,v.2.2.1,v.2.2.2} : Set ℂ)
    · exact mem_union_left _ (mem_filter.mpr ⟨hg,hx⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hg,Classical.byContradiction fun hu => hn ⟨hx,hu⟩⟩)
  rw [not_nonempty_iff_eq_empty.mp ht]
  exact Nat.zero_le _

end Directions.BandGap.Lift
