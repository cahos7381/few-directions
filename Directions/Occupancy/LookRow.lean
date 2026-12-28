module

public import Directions.Occupancy.LookConic
public import Directions.Occupancy.LoosePeel

/-!
# Recovering planar point sets from successful readings
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Views

open Corners Grid

variable {R : Finset ℝ} {P S B : Finset ℂ} {i j k L b : ℕ} {p q : ℂ}

def unrank (R : Finset ℝ) := Function.invFunOn (rank R) ↑R

def xRead (R : Finset ℝ) (t : Key) := unrank R t.1

def yRead (R : Finset ℝ) (L : ℕ) (t : Key) := unrank R (L*(t.1/L)+t.2.1)

def zRead (R : Finset ℝ) (L : ℕ) (t : Key) := unrank R (L*(t.1/L)+t.2.2)

def look (R : Finset ℝ) (L : ℕ) (t : Key) :=
  eye (xRead R t) (yRead R L t) (zRead R L t)

namespace Scene

variable (a : Scene S P R)

def shape (i : ℕ) := triangle (a.g.v i) (a.g.v (i+1)) (a.g.v (i+2))

theorem x_diff (hi : i+1 < S.card) : (a.g.v i).re ≠ (a.g.v (i+1)).re :=
  fun he => a.g.ne (by omega : i < i+1) hi (a.g.sep (a.g.mem _ (by omega)) (a.g.mem _ hi) he)

theorem read (hp : p ∈ P) (hi : i+2 < S.card) (hf : a.Fits L p i) :
    xRead R (a.record L i p) = slope p (a.g.v i) ∧
    yRead R L (a.record L i p) = slope p (a.g.v (i+1)) ∧
    zRead R L (a.record L i p) = slope p (a.g.v (i+2)) := by
  have hh (j : ℕ) (hj : j < S.card) (hn : p ≠ a.g.v j) :
      unrank R (a.index p j) = slope p (a.g.v j) :=
    (rank_inj R).leftInvOn_invFunOn (a.here hp hj hn)
  refine ⟨hh _ (by omega) hf.1.1,?_,?_⟩
  · simp only [yRead,Board.record,hf.2.1,Nat.div_add_mod]
    exact hh _ (by omega) hf.1.2.1
  simp only [zRead,Board.record,hf.2.1,hf.2.2,Nat.div_add_mod]
  exact hh _ hi hf.1.2.2

theorem distinct (hp : p ∈ P) (h₁ : i < j) (h₂ : j < S.card)
    (hn : p ≠ a.g.v i) (hm : p ≠ a.g.v j)
    (hc : ¬ST.Hit (Loose.secant (a.g.v i) (a.g.v j)) p) : slope p (a.g.v i) ≠ slope p (a.g.v j) := by
  intro he
  have hd : (a.g.v i).re ≠ (a.g.v j).re :=
    fun he => a.g.ne h₁ h₂ (a.g.sep (a.g.mem _ (h₁.trans h₂)) (a.g.mem _ h₂) he)
  have h : turn p (a.g.v i) (a.g.v j) ≠ 0 := by
    rw [cycle]
    exact fun ht => hc ((Loose.secant_iff hd).mpr ht)
  rw [turn_ratio (a.side hp (h₁.trans h₂) hn) (a.side hp h₂ hm),he,sub_self,mul_zero] at h
  contradiction

theorem consistent (hB : B ⊆ P) (hi : i+2 < S.card) (hc : ∀ p ∈ B, Loose.Clean a.g i p)
    {t : Key} (ht : t ∈ a.row B L i) :
    Agrees (a.shape i) (xRead R t) (yRead R L t) (zRead R L t) := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
  obtain ⟨hp,hf⟩ := mem_filter.mp hp
  have h := hB hp
  obtain ⟨hx,hy,hz⟩ := a.read h hi hf
  obtain ⟨hu,hv,hw⟩ := hf.1
  rw [hx,hy,hz]
  exact agrees (a.x_diff (by omega)) (a.side h (by omega) hu)
    (a.side h (by omega) hv) (a.side h hi hw) rfl rfl rfl
    (a.distinct h (by omega) (by omega) hu hv (hc p hp).1)
    (a.distinct h (by omega) hi hu hw (hc p hp).2.1)
    (a.distinct h (by omega) hi hv hw (hc p hp).2.2)

theorem look_inj (hB : B ⊆ P) (hi : i+2 < S.card)
    (hc : ∀ p ∈ B, Loose.Clean a.g i p) :
    Set.InjOn (look R L) ↑(a.row B L i) := by
  intro t ht u hu he
  obtain ⟨hx,hy,hz⟩ := (a.consistent hB hi hc ht).inject (a.consistent hB hi hc hu) he
  obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hu
  obtain ⟨hp,hf⟩ := mem_filter.mp hp
  obtain ⟨hq,hg⟩ := mem_filter.mp hq
  obtain ⟨hp₁,hp₂,hp₃⟩ := a.read (hB hp) hi hf
  obtain ⟨hq₁,hq₂,hq₃⟩ := a.read (hB hq) hi hg
  rw [hp₁,hq₁] at hx
  rw [hp₂,hq₂] at hy
  rw [hp₃,hq₃] at hz
  simp only [Board.record,Board.index,hx,hy,hz]

end Scene


namespace Scene

variable (a : Scene S P R) {I : Finset ℕ} {U : ℕ → Finset ℂ}

theorem thin_line (hB : ∀ i ∈ I, U i ⊆ P) (hi : i ∈ I) (ht : i+2 < S.card)
    (hs : a.Safe I U b) (hc : ∀ p ∈ U i, Loose.Clean a.g i p) (l : ℂ) (L : ℕ) :
    ((a.row (U i) L i).filter fun t => ST.Hit l (look R L t)).card ≤ b := by
  obtain ⟨q,hq,hv,hf⟩ := quad_witness (a.x_diff (by omega : i+1 < S.card))
    (a.g.oriented i _ _ (by omega) (by omega) ht).ne' l
  have ha : ((a.row (U i) L i).filter fun t => ST.Hit l (look R L t)) ⊆
      (locus (U i) q).image (a.record L i) := by
    intro t h
    obtain ⟨ht',hh⟩ := mem_filter.mp h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ht'
    obtain ⟨hu,hm⟩ := mem_filter.mp hp
    have hp := hB i hi hu
    obtain ⟨hx,hy,hz⟩ := a.read hp ht hm
    obtain ⟨h₁,h₂,h₃⟩ := hm.1
    rw [look,hx,hy,hz] at hh
    refine mem_image.mpr ⟨p,mem_filter.mpr ⟨hu,?_⟩,rfl⟩
    rw [hf]
    exact quad_zero (a.side hp (by omega) h₁) (a.side hp (by omega) h₂)
      (a.side hp ht h₃) (a.distinct hp (by omega) (by omega) h₁ h₂ (hc p hu).1) hh
  refine (card_le_card ha).trans (card_image_le.trans (hs _ hi _ hq ?_))
  intro x hx
  simp only [tri,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl
  · exact hv
  all_goals rw [hf];simp [quad,turn,det];left;ring

theorem separated (I : Finset ℕ) (hI : ∀ i ∈ I, i+2 < S.card) :
    ∃ J ⊆ I, I.card ≤ 2*J.card ∧ Set.InjOn (fun i => (a.shape i).t) ↑J := by
  let f := fun i => (a.shape i).t
  have hp : ∀ t ∈ I.image f, (I.filter fun i => f i = t).card ≤ 2 := by
    rintro t ht
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
    refine le_trans (card_le_card ?_) (a.g.parallel_le hI hj)
    intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    have hm := hI i hi
    have hn := hI j hj
    refine mem_filter.mpr ⟨hi,?_⟩
    change slope (a.g.v i) (a.g.v (i+1)) = slope (a.g.v j) (a.g.v (j+1)) at he
    rw [slope_symm,slope_symm (a.g.v j)] at he
    exact parallel (a.x_diff (by omega : j+1 < S.card)).symm
      (a.x_diff (by omega : i+1 < S.card)).symm he.symm
  have hc : I.card ≤ (I.image f).card*2 := by
    have h := sum_le_card_nsmul (I.image f) _ 2 hp
    rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem (fun _ hi => mem_image_of_mem f hi),
      smul_eq_mul] at h
    exact h
  choose! g hg using fun t (ht : t ∈ I.image f) => mem_image.mp ht
  have hi : Set.InjOn g ↑(I.image f) := by
    intro x hx y hy he
    rw [←(hg x hx).2,←(hg y hy).2,he]
  refine ⟨(I.image f).image g,image_subset_iff.mpr (fun t ht => (hg _ ht).1),?_,?_⟩
  · rw [card_image_of_injOn hi,mul_comm]
    exact hc
  intro i hi j hj he
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hi
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hj
  change f (g s) = f (g t) at he
  rw [(hg _ hs).2,(hg _ ht).2] at he
  rw [he]

end Scene

end Views

end Directions
