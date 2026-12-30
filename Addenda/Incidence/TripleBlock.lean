module

public import Addenda.Configurations.Axis

/-!
# Conjugate pairs of frequencies for a minimal set of vertices
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners
open scoped Classical

variable {O A B U X Y : Finset ℂ} {E : Finset (Finset ℂ)} {k m n : ℕ} {z : ℂ}

variable {u v w x y a b c d : ℂ} {l : ℝ} {s t : ℂ × ℂ} {h : ℕ}

open Trim LinearBound
variable {p r : ℂ}

namespace Triple

open Atoms Frequency

variable {K : ℕ} {i j : Mark} {S T : Finset Mark} {f g : ℂ}

def mass (p r x : ℂ) := p*x+r/x

def label (p r : ℂ) (K : ℕ) (x : ℂ) := (p*x)^K+(r/x)^K

theorem aggregate (X : Finset ℂ) (p r : ℂ) :
    ∑ x ∈ X, mass p r x = moment X p r := by
  simp only [mass,div_eq_mul_inv,sum_add_distrib,mul_sum,moment]

structure Block (Y : Finset ℂ) (p r : ℂ) (h K : ℕ) : Prop where
  pos : 0 < h
  cover : covers K (Y.card*2) ∨
    (∀ S ⊆ marks Y, ∑ i ∈ S, val p r i ≠ 0 →
      ∃ i ∈ S, ∃ j ∈ marks Y \ S, val p r j ^ K = val p r i ^ K)
  poly : Y ⊆ roots h
  axis : p ∈ roots h
  base : r ∈ roots h
  eq : moment Y p r = 0
  minimal : ∀ B ⊆ Y, B.Nonempty → moment B p r = 0 → B = Y

theorem Block.root (b : Block Y p r h K) (hi : i ∈ marks Y) : val p r i ∈ roots h := by
  have ht := mon_mem b.pos b.poly b.base hi
  rw [Atoms.val]
  split
  · exact mul_mem_roots b.pos b.axis ht
  rwa [one_mul]

theorem Block.nonzero (b : Block Y p r h K) (hx : x ∈ Y) : x ≠ 0 :=
  unit_ne (roots_unit b.pos (b.poly hx))

theorem Block.cross (b : Block Y p r h K) (hs : S ⊆ marks Y)
    (hn : ∑ i ∈ S, val p r i ≠ 0) :
    ∃ i ∈ S, ∃ j ∈ marks Y \ S, val p r j ^ K = val p r i ^ K := by
  rcases b.cover with c|c
  swap
  · exact c _ hs hn
  have hc : covers K (marks Y).card := by rw [mark_size];exact c
  have ht : ∑ i ∈ marks Y, ((1:ℚ):ℂ)*val p r i = 0 := by simpa using (Atoms.total p r Y).trans b.eq
  obtain ⟨i,hi,j,hj,he⟩ := link b.pos hc (fun _ hi => b.root hi) ht hs (by simpa using hn)
  have hz := unit_ne (roots_unit b.pos (b.root (hs hi)))
  rw [div_pow,div_eq_iff (pow_ne_zero _ hz),one_mul] at he
  exact ⟨_,hi,_,hj,he⟩

theorem Block.label_eq (b : Block Y p r h K) (hi : i ∈ marks Y) :
    label p r K i.1 = (val p r i)^K + (p*r)^K/(val p r i)^K := by
  have hd := unit_ne (roots_unit b.pos (b.root hi))
  rw [←flip_product (b.nonzero (mem_marks.mp hi)) p r,mul_pow,mul_div_cancel_left₀ _ (pow_ne_zero _ hd)]
  rcases i with ⟨x,_|_⟩ <;> simp [label,Atoms.val,mon,rev,add_comm]

theorem Block.common (b : Block Y p r h K) (hx : x ∈ Y) (hy : y ∈ Y) :
    label p r K x = label p r K y := by
  let B := Y.filter fun z => label p r K z = label p r K y
  have hb : B ⊆ Y := filter_subset ..
  have hm : y ∈ B := mem_filter.mpr ⟨hy,rfl⟩
  suffices he : B = Y from (mem_filter.mp (he.symm ▸ hx : x ∈ B)).2
  apply b.minimal B hb ⟨y,hm⟩
  by_contra hn
  have hs : marks B ⊆ marks Y := product_subset_product hb (Subset.refl _)
  obtain ⟨i,hi,j,hj,ht⟩ := b.cross hs (by rwa [Atoms.total])
  obtain ⟨hj,hu⟩ := mem_sdiff.mp hj
  apply hu
  refine mem_marks.mpr (mem_filter.mpr ⟨mem_marks.mp hj,?_⟩)
  rw [b.label_eq hj,ht,←b.label_eq (hs hi)]
  exact (mem_filter.mp (mem_marks.mp hi)).2

end Triple

end Trace

end Directions
