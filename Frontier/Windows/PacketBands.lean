/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.PacketRim

/-!
# Short shifts in a contact matrix stay in a narrow angular interval
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Flow
variable {Ω : Type*}

namespace Bands

variable {N M R T : ℕ} {a b : ℝ} {i j k : ℤ} {f : ℤ → ℤ → ℤ} {v : ℤ → ℝ}

theorem bucket (hm : 0 < M) (hi : i ∈ Tail.axis T) :
    i/(M:ℤ) ∈ Tail.axis (T/M+1) := by
  obtain ⟨hl,hh⟩ := mem_Icc.mp hi
  have ht : 0 < (M:ℤ) := by positivity
  have hl' := Int.ediv_le_ediv ht hl
  have hh' := Int.ediv_le_ediv ht hh
  rw [Int.neg_ediv,Int.sign_eq_one_of_pos ht] at hl'
  rw [Tail.axis,mem_Icc,Nat.cast_add,Nat.cast_one,Int.natCast_ediv]
  split at hl' <;> omega

theorem bucket_close (hm : 0 < M) (he : i/(M:ℤ) = j/(M:ℤ)) :
    (i-j).natAbs ≤ M := by
  have ht : 0 < (M:ℤ) := by positivity
  have hi := Int.emod_add_mul_ediv i M
  rw [he] at hi
  have hj := Int.emod_add_mul_ediv j M
  have := Int.emod_lt_of_pos i ht
  have := Int.emod_lt_of_pos j ht
  have := Int.emod_nonneg i ht.ne'
  have := Int.emod_nonneg j ht.ne'
  omega

def band (v : ℤ → ℝ) (f : ℤ → ℤ → ℤ) (a b : ℝ) (N M : ℕ) (k : ℤ) :=
  (Tail.axis N ×ˢ Tail.axis N).filter fun p => v p.1=a ∧ v p.2=b ∧ f p.1 p.2/(M:ℤ)=k

theorem swapped (hs : ∀ i j, f i j = f j i) :
    (band v f a b N M k).image Prod.swap = band v f b a N M k := by
  ext ⟨x,y⟩
  constructor
  · intro h
    obtain ⟨⟨u,z⟩,hh,h'⟩ := mem_image.mp h
    obtain ⟨rfl,rfl⟩ : z=x ∧ u=y := Prod.mk.inj h'
    obtain ⟨h,hu,hz,hk⟩ := mem_filter.mp hh
    exact mem_filter.mpr ⟨mem_product.mpr (mem_product.mp h).symm,hz,hu,by rw [hs];exact hk⟩
  intro h
  obtain ⟨h,hu,hz,hk⟩ := mem_filter.mp h
  exact mem_image.mpr ⟨(y,x),mem_filter.mpr
    ⟨mem_product.mpr (mem_product.mp h).symm,hz,hu,by rw [hs];exact hk⟩,rfl⟩

theorem band_convex (hm : 0 < M) (hb : BetweenRows v f) (hn : a ≠ b) :
    Convex v (band v f a b N M k) := by
  intro x u z y hx hz hu hl hr
  obtain ⟨hx,hxa,hyb,hxi⟩ := mem_filter.mp hx
  obtain ⟨hz,hza,_,hzi⟩ := mem_filter.mp hz
  dsimp only at hxa hyb hxi hza hzi
  have h₁ := (mem_Icc.mp (mem_product.mp hx).1).1
  have h₂ := (mem_Icc.mp (mem_product.mp hz).1).2
  have hv := hu.trans hxa
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨h₁.trans hl,hr.trans h₂⟩,
    (mem_product.mp hx).2⟩,hv,hyb,?_⟩
  have h := hb hu.symm (hv.trans hza.symm) (hv.trans_ne (hn.trans_eq hyb.symm)) hl hr
  have ht : 0 < (M:ℤ) := by positivity
  dsimp only
  rcases le_total (f x y) (f z y) with he|he
  · rw [min_eq_left he,max_eq_right he] at h
    exact le_antisymm ((Int.ediv_le_ediv ht h.2).trans_eq hzi)
      (hxi.symm.trans_le (Int.ediv_le_ediv ht h.1))
  rw [min_eq_right he,max_eq_left he] at h
  exact le_antisymm ((Int.ediv_le_ediv ht h.2).trans_eq hxi)
    (hzi.symm.trans_le (Int.ediv_le_ediv ht h.1))

def cost (R : ℕ) := (2*R+2)*(2*(2*R+1))

theorem band_leaks (hm : 0 < M) (hb : BetweenRows v f) (hs : ∀ i j, f i j = f j i)
    (hn : a ≠ b) (N R : ℕ) (k : ℤ) :
    (leaks v (band v f a b N M k) R).card ≤ cost R * (2*N+1) := by
  apply leaks_size
  · apply rim_size (band_convex hm hb hn) _ (filter_subset ..)
    exact fun _ _ _ hx hz => (mem_filter.mp hx).2.1.trans (mem_filter.mp hz).2.1.symm
  rw [swapped hs]
  apply rim_size (band_convex hm hb hn.symm) _ (filter_subset ..)
  exact fun _ _ _ hx hz => (mem_filter.mp hx).2.1.trans (mem_filter.mp hz).2.1.symm

def Quick (v : ℤ → ℝ) (f : ℤ → ℤ → ℤ) (R M : ℕ) (x y : ℤ) : Prop :=
  ∀ ⦃u z⦄, v u=v x → v z=v y → (u-x).natAbs ≤ R → (z-y).natAbs ≤ R →
    (f u z-f x y).natAbs ≤ M

def faults (v : ℤ → ℝ) (f : ℤ → ℤ → ℤ) (a b : ℝ) (N R T M : ℕ) :=
  (Tail.axis N ×ˢ Tail.axis N).filter fun p =>
    v p.1=a ∧ v p.2=b ∧ v p.1 ≠ v p.2 ∧ f p.1 p.2 ∈ Tail.axis T ∧ ¬Quick v f R M p.1 p.2

theorem faults_bound (hm : 0 < M) (hb : BetweenRows v f) (hs : ∀ i j, f i j = f j i)
    (a b : ℝ) (N R T : ℕ) :
    (faults v f a b N R T M).card ≤ (2*(T/M+1)+1)*(cost R * (2*N+1)) := by
  by_cases hn : a=b
  · have h : faults v f a b N R T M = ∅ := by
      apply eq_empty_of_forall_notMem
      intro p hp
      obtain ⟨_,ha,hb,he,_⟩ := mem_filter.mp hp
      exact he (ha.trans (hn.trans hb.symm))
    simp [h]
  let E (k : ℤ) := leaks v (band v f a b N M k) R
  have hh : faults v f a b N R T M ⊆ (Tail.axis (T/M+1)).biUnion E := by
    rintro ⟨x,y⟩ h
    obtain ⟨h,ha,hb,_,ht,hq⟩ := mem_filter.mp h
    refine mem_biUnion.mpr ⟨_,bucket hm ht,mem_filter.mpr
      ⟨mem_filter.mpr ⟨h,ha,hb,rfl⟩,?_⟩⟩
    by_contra! he
    apply hq
    intro u z hu hz hx hy
    exact bucket_close hm (mem_filter.mp (he u z hu hz hx hy)).2.2.2
  rw [←Tail.size_axis (T/M+1)]
  exact (card_le_card hh).trans (card_biUnion_le_card_mul _ _ _
    (fun k _ => band_leaks hm hb hs hn N R k))

end Bands

end Flow

end Directions.BandGap.Lift.Rank.Wild
