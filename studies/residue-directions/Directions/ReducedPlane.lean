/-
Few Directions Project. Apache-2.0.
-/
module

public import Directions.GaugeResidue
public import Directions.ShortArcs
public import Directions.JetResidue

/-!
# Unary and planar reduction of a configuration

The sets attached to residual directions count original directions, with
multiplicities removed. Directions between points reducing to the same
position are left unassigned in this counting argument.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.MarkedSlope
open LocalHasse

variable {F ι δ : Type*} [Field F] {V : Gauge F} {x y : ι → F} {d : ι → ι → δ}
  {S A : Finset ι} {p e n : ℕ}

structure Integral (V : Gauge F) (S : Finset ι) (x y : ι → F) : Prop where
  x : ∀ i ∈ S, V.ge 0 (x i)
  y : ∀ i ∈ S, V.ge 0 (y i)

theorem Integral.swap (h : Integral V S x y) : Integral V S y x := ⟨h.y,h.x⟩

theorem Integral.mono (h : Integral V S x y) (ha : A ⊆ S) : Integral V A x y :=
  ⟨fun _ hi => h.x _ (ha hi), fun _ hi => h.y _ (ha hi)⟩

def pos (V : Gauge F) (x y : ι → F) (i : ι) : V.residue × V.residue :=
  (V.red (x i), V.red (y i))

def cloud (V : Gauge F) (S : Finset ι) (x y : ι → F) := S.image (pos V x y)

def cell (V : Gauge F) (S : Finset ι) (x y : ι → F) (a : V.residue × V.residue) :=
  S.filter fun i => pos V x y i = a

def mass (V : Gauge F) (S : Finset ι) (x y : ι → F) (a : V.residue × V.residue) :=
  (cell V S x y a).card

theorem sum_mass (V : Gauge F) (S : Finset ι) (x y : ι → F) :
    (∑ a ∈ cloud V S x y, mass V S x y a) = S.card :=
  (card_eq_sum_card_image (pos V x y) S).symm

theorem cell_sub {a : V.residue × V.residue} : cell V S x y a ⊆ S := filter_subset ..

def dir {K : Type*} [Field K] : K × K → K × K → Option K := direction Prod.fst Prod.snd

def Arc {K : Type*} [Field K] (J : Finset (K × K)) : Prop :=
  ∀ a ∈ J, ∀ b ∈ J, ∀ c ∈ J, a ≠ b → a ≠ c → b ≠ c →
    area Prod.fst Prod.snd a b a c ≠ 0

theorem Arc.drawing {K : Type*} [Field K] {J : Finset (K × K)} (h : Arc J) :
    Drawing J Prod.fst Prod.snd dir :=
  coordinates (fun _ _ _ _ hx hy => Prod.ext hx hy) h

theorem parallel {K : Type*} [Field K] {a b c f : K × K} (hab : a ≠ b) (hcf : c ≠ f)
    (h : area Prod.fst Prod.snd a b c f = 0) : dir a b = dir c f := by
  unfold area at h
  have he := sub_eq_zero.mp h
  by_cases ha : a.1-b.1 = 0
  · have hb : a.2-b.2 ≠ 0 := fun hn => hab (Prod.ext (sub_eq_zero.mp ha) (sub_eq_zero.mp hn))
    have hc : c.1-f.1 = 0 := (mul_eq_zero.mp (he.symm.trans (by rw [ha,zero_mul]))).resolve_left hb
    simp [dir,direction,code,ha,hc]
  have hc : c.1-f.1 ≠ 0 := by
    intro hz
    have hf := (mul_eq_zero.mp (he.trans (by rw [hz,mul_zero]))).resolve_left ha
    exact hcf (Prod.ext (sub_eq_zero.mp hz) (sub_eq_zero.mp hf))
  have hg : (a.2-b.2)/(a.1-b.1) = (c.2-f.2)/(c.1-f.1) :=
    (div_eq_div_iff ha hc).mpr (he.symm.trans (mul_comm ..))
  simp [dir,direction,code,ha,hc,hg]

theorem Integral.area_red (h : Integral V S x y) {i j k l : ι}
    (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (hl : l ∈ S) :
    V.red (area x y i j k l) =
      area Prod.fst Prod.snd (pos V x y i) (pos V x y j) (pos V x y k) (pos V x y l) := by
  have h₁ := V.ge_sub (h.x _ hi) (h.x _ hj)
  have h₂ := V.ge_sub (h.y _ hi) (h.y _ hj)
  have h₃ := V.ge_sub (h.x _ hk) (h.x _ hl)
  have h₄ := V.ge_sub (h.y _ hk) (h.y _ hl)
  unfold area pos
  rw [V.red_sub (V.ge_mul h₁ h₄) (V.ge_mul h₂ h₃),V.red_mul h₁ h₄,V.red_mul h₂ h₃,
    V.red_sub (h.x _ hi) (h.x _ hj),V.red_sub (h.y _ hk) (h.y _ hl),
    V.red_sub (h.y _ hi) (h.y _ hj),V.red_sub (h.x _ hk) (h.x _ hl)]

theorem Drawing.parallel_red (h : Drawing S x y d) (hg : Integral V S x y) {i j k l : ι}
    (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (hl : l ∈ S)
    (hij : pos V x y i ≠ pos V x y j) (hkl : pos V x y k ≠ pos V x y l)
    (he : d i j = d k l) :
    dir (pos V x y i) (pos V x y j) = dir (pos V x y k) (pos V x y l) := by
  apply parallel hij hkl
  rw [← hg.area_red hi hj hk hl,h.same i hi j hj k hk l hl he,V.red_zero]

def over (V : Gauge F) (S : Finset ι) (x y : ι → F) (d : ι → ι → δ) (v : Option V.residue) :=
  ((S ×ˢ S).filter fun u => pos V x y u.1 ≠ pos V x y u.2 ∧
    dir (pos V x y u.1) (pos V x y u.2) = v).image fun u => d u.1 u.2

theorem over_sub {v : Option V.residue} : over V S x y d v ⊆ allDirs d S := by
  intro t ht
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
  obtain ⟨hu,hn,_⟩ := mem_filter.mp hu
  exact mem_image.mpr ⟨u,mem_filter.mpr ⟨hu,ne_of_apply_ne _ hn⟩,rfl⟩

theorem Drawing.over_disjoint (h : Drawing S x y d) (hg : Integral V S x y)
    {v w : Option V.residue} (hv : v ≠ w) :
    Disjoint (over V S x y d v) (over V S x y d w) := by
  apply disjoint_left.mpr
  intro t ht ht'
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
  obtain ⟨u',hu',he⟩ := mem_image.mp ht'
  obtain ⟨hu,hn,hv'⟩ := mem_filter.mp hu
  obtain ⟨hu',hn',hw'⟩ := mem_filter.mp hu'
  obtain ⟨hi,hj⟩ := mem_product.mp hu
  obtain ⟨hk,hl⟩ := mem_product.mp hu'
  exact hv (hv'.symm.trans ((h.parallel_red hg hi hj hk hl hn hn' he.symm).trans hw'))

theorem Drawing.over_sum (h : Drawing S x y d) (hg : Integral V S x y)
    (U : Finset (Option V.residue)) :
    (∑ v ∈ U, (over V S x y d v).card) ≤ (allDirs d S).card := by
  have hd : (↑U : Set (Option V.residue)).PairwiseDisjoint (over V S x y d) :=
    fun _ _ _ _ hne => h.over_disjoint hg hne
  rw [← card_biUnion hd]
  exact card_le_card (biUnion_subset.mpr fun _ _ => over_sub)

end Directions.MarkedSlope
