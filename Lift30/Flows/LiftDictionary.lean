/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.LiftRich
public import Lift30.Incidence.CapFrames

/-!
# Reading a lifted configuration in a finite sample

The labels lie in a plane. A single label may stand for several original
directions. Given the two fixed labels at the anchor, each additional
label gives a bounded list of five-direction records if all three
joining lines have bounded degree.
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical

namespace Directions.BandGap.Lift

variable {P D : Finset ℂ} {G : ℂ → Finset ℂ} {B k K m : ℕ} {x u y z p q r : ℂ}

abbrev Quad := ℂ × ℂ × ℂ × ℂ

/-- A direction and an index in a finite list specify a single mate at each basepoint. -/
def mate (P : Finset ℂ) (d : ℂ × ℕ) (x : ℂ) : ℂ :=
  let Z := P.filter fun u => code (u-x) = d.1
  if h : d.2 < Fintype.card Z then
    ((Fintype.equivFin Z).symm ⟨d.2,h⟩).val
  else x

theorem mate_eq (hp : LineBound P B) (x : ℂ) (hu : u ∈ P) :
    ∃ i ∈ range B, mate P (code (u-x),i) x = u := by
  let Z := P.filter fun a => code (a-x) = code (u-x)
  let a : Z := ⟨u,mem_filter.mpr ⟨hu,rfl⟩⟩
  let i := Fintype.equivFin Z a
  have hi : i.val < B := i.isLt.trans_le ((Fintype.card_coe Z).le.trans (hp.code_count x _))
  refine ⟨i.val,mem_range.mpr hi,?_⟩
  change (if h : i.val < Fintype.card Z then
    ((Fintype.equivFin Z).symm ⟨i.val,h⟩).val else x) = u
  rw [dite_eq_left i.isLt]
  exact congrArg Subtype.val ((Fintype.equivFin Z).symm_apply_apply a)

def tags (D : Finset ℂ) (G : ℂ → Finset ℂ) (B : ℕ) :=
  D.biUnion fun p => {p} ×ˢ G p ×ˢ range B

theorem tag_mem {i : ℕ} (hp : p ∈ D) (hu : u ∈ G p) (hi : i ∈ range B) :
    (p,u,i) ∈ tags D G B :=
  mem_biUnion.mpr ⟨p,hp,mem_product.mpr ⟨mem_singleton_self _,mem_product.mpr ⟨hu,hi⟩⟩⟩

theorem tags_size (hg : ∀ d ∈ D, (G d).card ≤ B) : (tags D G B).card ≤ D.card * B^2 := by
  apply card_biUnion_le.trans
  rw [← Nat.cast_id D.card,← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro d hd
  simpa [sq] using Nat.mul_le_mul_right B (hg d hd)

def pool (D : Finset ℂ) (G : ℂ → Finset ℂ) (k : ℕ) (p q : ℂ) :=
  if (link D p q).card ≤ k then (link D p q).biUnion G else ∅

theorem pool_size (hg : ∀ d ∈ D, (G d).card ≤ B) (k : ℕ) (p q : ℂ) :
    (pool D G k p q).card ≤ k*B := by
  unfold pool
  split
  next h =>
    apply card_biUnion_le.trans
    have he := sum_le_card_nsmul (link D p q) (fun d => (G d).card) B
      (fun d hd => hg d (mem_filter.mp hd).1)
    simp only [nsmul_eq_mul,Nat.cast_id] at he
    exact he.trans (Nat.mul_le_mul_right _ h)
  simp

def dictionary (D : Finset ℂ) (G : ℂ → Finset ℂ) (k : ℕ) (p q : ℂ) : Finset Sift.Five :=
  D.biUnion fun r => G q ×ˢ G r ×ˢ pool D G k q r ×ˢ pool D G k p q ×ˢ pool D G k p r

theorem dictionary_size (hg : ∀ d ∈ D, (G d).card ≤ B) (k : ℕ) (p : ℂ) (hq : q ∈ D) :
    (dictionary D G k p q).card ≤ D.card * (B^2*(k*B)^3) := by
  apply card_biUnion_le.trans
  rw [← Nat.cast_id D.card,← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro r hr
  simp only [card_product]
  exact (Nat.mul_le_mul (hg q hq) (Nat.mul_le_mul (hg r hr) (Nat.mul_le_mul
    (pool_size hg k q r) (Nat.mul_le_mul (pool_size hg k p q) (pool_size hg k p r))))).trans_eq
      (by ring)

def stack (P D : Finset ℂ) (G : ℂ → Finset ℂ) (k : ℕ)
    (a : (ℂ × ℂ × ℕ) × (ℂ × ℂ × ℕ)) : Finset Quad :=
  (LineBound.goodFrames P (dictionary D G k a.1.1 a.2.1) (mate P a.1.2)).image fun v =>
    (v.1,mate P a.1.2 v.1,v.2,mate P a.2.2 v.1)

def library (P D : Finset ℂ) (G : ℂ → Finset ℂ) (B k : ℕ) : Finset Quad :=
  (tags D G B ×ˢ tags D G B).biUnion (stack P D G k)

theorem library_size (hp : LineBound P B) (hg : ∀ d ∈ D, (G d).card ≤ B) (hd : D.card ≤ m*P.card)
    (hn : LineBound.viewLimit B K (m*(B^2*(k*B)^3)) ≤ P.card) :
    K*(library P D G B k).card ≤ (D.card*B^2)^2 * P.card^2 := by
  have he (a) (ha : a ∈ tags D G B ×ˢ tags D G B) : K*(stack P D G k a).card ≤ P.card^2 := by
    obtain ⟨q,hq,hq'⟩ := mem_biUnion.mp (mem_product.mp ha).2
    have hh : a.2.1 = q := mem_singleton.mp (mem_product.mp hq').1
    have hb := dictionary_size hg k a.1.1 (hh.symm ▸ hq : a.2.1 ∈ D)
    have hu := hb.trans (Nat.mul_le_mul_right _ hd)
    rw [mul_right_comm m] at hu
    exact (Nat.mul_le_mul_left _ card_image_le).trans
      (LineBound.frames_few hp hn hu (mate P a.1.2)).le
  apply (Nat.mul_le_mul_left K card_biUnion_le).trans
  rw [mul_sum]
  have hh := sum_le_card_nsmul _ _ _ he
  rw [nsmul_eq_mul,Nat.cast_id,card_product,← sq] at hh
  exact hh.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (tags_size hg) _))

theorem library_mem (hp : LineBound P B) (hf : LineBound.Pinned P x u y z)
    (hu : p ∈ D) (hz : q ∈ D) (hy : r ∈ D)
    (hp' : code (u-x) ∈ G p) (hq' : code (z-x) ∈ G q) (hr' : code (y-x) ∈ G r)
    (h₁ : code (z-y) ∈ pool D G k q r) (h₂ : code (z-u) ∈ pool D G k p q)
    (h₃ : code (y-u) ∈ pool D G k p r) :
    (x,u,y,z) ∈ library P D G B k := by
  obtain ⟨i,hi,he⟩ := mate_eq hp x hf.1.move
  obtain ⟨j,hj,he'⟩ := mate_eq hp x hf.1.extra
  refine mem_biUnion.mpr ⟨((p,code (u-x),i),(q,code (z-x),j)),
    mem_product.mpr ⟨tag_mem hu hp' hi,tag_mem hz hq' hj⟩,?_⟩
  apply mem_image.mpr
  refine ⟨(x,y),?_,?_⟩
  · refine mem_filter.mpr ⟨mem_product.mpr ⟨hf.1.left,hf.1.right⟩,z,?_,?_⟩
    · exact he.symm ▸ hf
    change Sift.word x (mate P (code (u-x),i) x) y z ∈ dictionary D G k p q
    rw [he]
    exact mem_biUnion.mpr ⟨r,hy,mem_product.mpr ⟨hq',mem_product.mpr
      ⟨hr',mem_product.mpr ⟨h₁,mem_product.mpr ⟨h₂,h₃⟩⟩⟩⟩⟩
  · simp only [he,he']

end Directions.BandGap.Lift
