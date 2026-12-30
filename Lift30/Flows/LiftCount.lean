/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.LiftDictionary

/-!
# A finite estimate for four points with lifted labels

A label stands for at most B genuine directions. An upper bound H is
required on just the three parameter lines joining labels at the centre.
No incidence condition on other parameter lines is required.
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical

namespace Directions.BandGap.Lift

variable {P D : Finset ℂ} {G : ℂ → Finset ℂ} {B k K m H : ℕ}
  {x u y z p q r : ℂ}

def spoil (P D : Finset ℂ) (G : ℂ → Finset ℂ) (B k H : ℕ) : Finset Quad :=
  (crowded D k H).biUnion fun a =>
    ((P ×ˢ P) ×ˢ ((G a.1 ×ˢ range B) ×ˢ (G a.2 ×ˢ range B))).image fun v =>
      (v.1.1,mate P v.2.1 v.1.1,v.1.2,mate P v.2.2 v.1.1)

theorem spoil_mem (hp : LineBound P B) (hx : x ∈ P) (hu : u ∈ P) (hy : y ∈ P) (hz : z ∈ P)
    (hc : (p,q) ∈ crowded D k H) (hu' : code (u-x) ∈ G p) (hz' : code (z-x) ∈ G q) :
    (x,u,y,z) ∈ spoil P D G B k H := by
  obtain ⟨i,hi,he⟩ := mate_eq hp x hu
  obtain ⟨j,hj,he'⟩ := mate_eq hp x hz
  refine mem_biUnion.mpr ⟨(p,q),hc,mem_image.mpr ⟨((x,y),((code (u-x),i),(code (z-x),j))),
    mem_product.mpr ⟨mem_product.mpr ⟨hx,hy⟩,mem_product.mpr ⟨mem_product.mpr ⟨hu',hi⟩,
      mem_product.mpr ⟨hz',hj⟩⟩⟩,?_⟩⟩
  simp only [he,he']

theorem spoil_size (P : Finset ℂ) (hg : ∀ d ∈ D, (G d).card ≤ B) (k H : ℕ) :
    (spoil P D G B k H).card ≤ (crowded D k H).card * (P.card^2*B^4) := by
  apply card_biUnion_le.trans
  rw [← Nat.cast_id (crowded D k H).card,← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro a ha
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp ha).1
  apply card_image_le.trans
  simp only [card_product,card_range]
  rw [show P.card^2*B^4 = P.card*P.card*((B*B)*(B*B)) by ring]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ (hg _ ha))
    (Nat.mul_le_mul_right _ (hg _ hb)))

def rotate (v : Quad) : Quad := (v.1,v.2.2.1,v.2.2.2,v.2.1)
def flip (v : Quad) : Quad := (v.1,v.2.1,v.2.2.2,v.2.2.1)

def catalogue (P D : Finset ℂ) (G : ℂ → Finset ℂ) (B k H : ℕ) : Finset Quad :=
  let S := spoil P D G B k H
  library P D G B k ∪ S ∪ S.image rotate ∪ S.image flip

structure Side (D : Finset ℂ) (G : ℂ → Finset ℂ) (H : ℕ) (p q d : ℂ) : Prop where
  regular : p.re ≠ q.re
  cap : (link D p q).card ≤ H
  join : ∃ b ∈ link D p q, d ∈ G b

theorem Side.small {a : ℂ} (h : Side D G H p q a) (hp : p ∈ D) (hq : q ∈ D)
    (hs : (p,q) ∉ crowded D k H) : a ∈ pool D G k p q := by
  have hu : (link D p q).card ≤ k := by
    by_contra! he
    exact hs (mem_filter.mpr ⟨mem_product.mpr ⟨hp,hq⟩,h.regular,he.le,h.cap⟩)
  rw [pool,ite_eq_left hu]
  exact mem_biUnion.mpr h.join

def Recorded (P D : Finset ℂ) (G : ℂ → Finset ℂ) (H : ℕ) (v : Quad) : Prop :=
  let x := v.1
  let u := v.2.1
  let y := v.2.2.1
  let z := v.2.2.2
  LineBound.Pinned P x u y z ∧ ∃ p ∈ D, ∃ q ∈ D, ∃ r ∈ D,
    code (u-x) ∈ G p ∧ code (z-x) ∈ G q ∧ code (y-x) ∈ G r ∧
    Side D G H p q (code (z-u)) ∧ Side D G H q r (code (z-y)) ∧ Side D G H p r (code (y-u))

theorem recorded_sub (hp : LineBound P B) (k : ℕ) (v : Quad) (h : Recorded P D G H v) :
    v ∈ catalogue P D G B k H := by
  obtain ⟨x,u,y,z⟩ := v
  obtain ⟨hpin,p,hp',q,hq,r,hr,hu,hz,hy,h₁,h₂,h₃⟩ := h
  have hf := hpin.1
  simp only [catalogue,mem_union]
  by_cases h₃' : (p,r) ∈ crowded D k H
  · right
    exact mem_image.mpr ⟨(x,u,z,y),spoil_mem hp hf.left hf.move hf.extra hf.right
      h₃' hu hy,rfl⟩
  left
  by_cases h₂' : (q,r) ∈ crowded D k H
  · right
    exact mem_image.mpr ⟨(x,z,u,y),spoil_mem hp hf.left hf.extra hf.move hf.right
      h₂' hz hy,rfl⟩
  left
  by_cases h₁' : (p,q) ∈ crowded D k H
  · right
    exact spoil_mem hp hf.left hf.move hf.right hf.extra h₁' hu hz
  left
  exact library_mem hp hpin hp' hq hr hu hz hy (h₂.small hq hr h₂')
    (h₁.small hp' hq h₁') (h₃.small hp' hr h₃')

theorem catalogue_bound (hp : LineBound P B) (hg : ∀ d ∈ D, (G d).card ≤ B)
    (hd : D.card ≤ m*P.card) (hn : LineBound.viewLimit B K (m*(B^2*(k*B)^3)) ≤ P.card) (hk : 0 < k)
    (H : ℕ) :
    k*K*(catalogue P D G B k H).card ≤
      k*((D.card*B^2)^2 * P.card^2) + 3*K*((8*k*H*D.card + 1152*D.card^2)*(P.card^2*B^4)) := by
  have hu : (catalogue P D G B k H).card ≤
      (library P D G B k).card + 3*(spoil P D G B k H).card := by
    let S := spoil P D G B k H
    let A := library P D G B k
    have h₁ := card_union_le (A ∪ S ∪ S.image rotate) (S.image flip)
    have h₂ := card_union_le (A ∪ S) (S.image rotate)
    have h₃ := card_union_le A S
    have h₄ : (S.image rotate).card ≤ S.card := card_image_le
    have h₅ : (S.image flip).card ≤ S.card := card_image_le
    change (A ∪ S ∪ S.image rotate ∪ S.image flip).card ≤ A.card + 3*S.card
    omega
  have he : k*(spoil P D G B k H).card ≤
      (8*k*H*D.card+1152*D.card^2)*(P.card^2*B^4) := by
    apply (Nat.mul_le_mul_left k (spoil_size P hg k H)).trans
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (crowded_size D hk H)
  apply (Nat.mul_le_mul_left (k*K) hu).trans
  rw [mul_add]
  apply Nat.add_le_add
  · rw [mul_assoc]
    exact Nat.mul_le_mul_left k (library_size hp hg hd hn)
  rw [show k*K*(3*(spoil P D G B k H).card) = 3*K*(k*(spoil P D G B k H).card) by ring]
  exact Nat.mul_le_mul_left _ he

end Directions.BandGap.Lift
