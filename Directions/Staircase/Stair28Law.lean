module

public import Directions.Staircase.Stair28Windows

/-!
# Uniform degree minimization between elliptic witnesses and prescribed slopes
-/

@[expose] public section
noncomputable section

open Finset Complex Filter
open scoped Topology Classical

namespace Directions
open Arithmetic Literal Wiring.Sectors
namespace Arithmetic.Stair

variable {P V : Finset ℂ} {K : IntermediateField ℚ ℝ} {n m M k t h q d : ℕ}

abbrev Class := IntermediateField ℚ ℝ → ℕ → ℕ → Prop
variable {F : Class}

/-- Work with the degree of a number field, permitting the field to vary. -/
def least (F : Class) (n M : ℕ) := sInf {d | HasBudget F n M d}

def Optimal (n M D : ℕ) :=
  ∃ h, Allowed n M h ∧ 2*D=h.totient ∧ ∀ t, Allowed n M t → h.totient ≤ t.totient

def Reduces (F : Class) (n M : ℕ) : Prop :=
  ∀ K : IntermediateField ℚ ℝ, ∀ m≤M, F K n m → SpectrumTest K n m

def Includes (F : Class) : Prop :=
  ∀ ⦃K : IntermediateField ℚ ℝ⦄ ⦃n m⦄, EllipseCount K n m → F K n m

theorem solve (hi : Includes F) (hr : Reduces F n M) (hn : 0<n) (hM : n≤M)
    (hm : M+7≤2*n) :
    IsLeast {d | HasBudget F n M d} (least F n M) ∧ Optimal n M (least F n M) := by
  obtain ⟨h,hw,hmin⟩ := minimum hM
  obtain ⟨⟨K,hk,hd,m,hb,he⟩,h₂⟩ := hw.attain hn hm
  have ht : IsLeast {d | HasBudget F n M d} (h.totient/2) := by
    refine ⟨⟨K,hk,hd,m,hb,hi he⟩,?_⟩
    rintro d ⟨L,hL,rfl,u,hu,hc⟩
    obtain ⟨t,ha,hφ⟩ := possible (hr L u hu hc) hu
    have := (hmin t ha).trans hφ
    omega
  have hv : least F n M = h.totient/2 := ht.csInf_eq
  rw [hv]
  exact ⟨ht,h,hw,h₂,hmin⟩

/-- A convex subset may have cardinality as small as a fixed multiple of n^(7/10).
A configuration in convex position qualifies already at the separate linear threshold. -/
def Broad (P : Finset ℂ) :=
  (∀ x∈P, Vertex P x) ∨ NearConic P ∨
    ∃ V⊆P, (∀ x∈V, Vertex V x) ∧ 10^94*P.card^7 ≤ V.card^10

def BroadCount (K : IntermediateField ℚ ℝ) (n m : ℕ) :=
  ∃ P : Finset ℂ, P.card=n ∧ General P ∧ Over K P ∧ Broad P ∧ (lines P).card=m

def ConvexCount (K : IntermediateField ℚ ℝ) (n m : ℕ) :=
  ∃ P : Finset ℂ, P.card=n ∧ General P ∧ (∀ z∈P, PointOver K z) ∧
    (∀ z∈P, Vertex P z) ∧ (lines P).card=m

theorem inclBroad : Includes BroadCount := by
  rintro K n m ⟨P,⟨hp,hg,_,hv,hc⟩,he⟩
  exact ⟨P,hc,hg,of_coordinates hp,.inl hv,he⟩

theorem inclConvex : Includes ConvexCount := by
  rintro K n m ⟨P,⟨hp,hg,_,hv,hc⟩,he⟩
  exact ⟨P,hc,hg,hp,hv,he⟩

theorem Broad.circular (hp : Broad P) (hg : General P) (hn : 60000000000000 ≤ P.card)
    (hm : (lines P).card+7 ≤ 2*P.card) : EllipseOrCentre P := by
  apply seven_of_alternatives hg hm
  rcases hp with hv|ht
  · exact Views.improved (by decide : 0<1) (by rwa [seven_explicit]) hg (by omega)
      (Subset.refl _) hv (by omega)
  have hc : NearConic P := ht.elim id (by
    rintro ⟨V,hs,hv,hq⟩
    exact conic_tenth hg (by omega) (by omega) hs hv hq)
  obtain ⟨A,ha,he,hl⟩ := hc
  exact Corners.alternatives_of_large_conic hg ha he (by omega) (by omega)

theorem redBroad (hn : 60000000000000 ≤ n) (hm : M+7≤2*n) :
    Reduces BroadCount n M := by
  rintro K m hl ⟨P,rfl,hg,hp,hb,rfl⟩
  exact hp.spectrum hg (hb.circular hg hn (by omega)) (by omega)

theorem redConvex (hn : 60000000000000 ≤ n) (hm : M+7≤2*n) :
    Reduces ConvexCount n M := by
  rintro K m hl ⟨P,hc,hg,hp,hb,he⟩
  exact redBroad hn hm K m hl ⟨P,hc,hg,of_coordinates hp,.inl hb,he⟩

theorem Optimal.eq {d' : ℕ} (ho : Optimal n M d) (hr : Optimal n M d') : d=d' := by
  obtain ⟨h,hh,he,hm⟩ := ho
  obtain ⟨j,hj,hf,hl⟩ := hr
  have := hm j hj
  have := hl h hh
  omega

theorem convex_broad (hn : 60000000000000 ≤ n) (hM : n≤M) (hm : M+7≤2*n) :
    least ConvexCount n M = least BroadCount n M :=
  (solve inclConvex (redConvex hn hm) (by omega) hM hm).2.eq
    (solve inclBroad (redBroad hn hm) (by omega) hM hm).2

theorem inclField : Includes FieldCount := by
  intro K n m hs
  exact hs.field

theorem inclFrame : Includes FrameCount := by
  intro K n m hs
  exact hs.field.frame

theorem redFrame {α : ℝ} (ha : α<69880/45961) :
    ∃ N : ℕ, ∀ n M : ℕ, N≤n → (M:ℝ)≤α*n → Reduces FrameCount n M := by
  obtain ⟨N,h⟩ := jamison_escape_chief ha
  refine ⟨max 55002 N,?_⟩
  rintro n M hn hM K m hl ⟨P,rfl,hg,hp,rfl⟩
  rw [card_slopes] at hl ⊢
  have he : ((lines P).card:ℝ) ≤ α*P.card := (Nat.cast_le.mpr hl).trans hM
  have hh : (lines P).card+7 ≤ 2*P.card := by
    have hl' : ((lines P).card:ℝ) ≤ 8/5*P.card :=
      he.trans (mul_le_mul_of_nonneg_right (by linarith only [ha]) (by positivity))
    have hs : 5*(lines P).card≤8*P.card := by
      exact_mod_cast (show (5:ℝ)*(lines P).card≤8*P.card by linarith only [hl'])
    omega
  have hj := no_three_iff.mp hg
  have hd := h P hj (by omega) he
  exact hp.spectrum hj (seven_of_alternatives hj hh
    (near_alternatives hj (by omega) hd (by omega))) hh

theorem Reduces.field (h : Reduces FrameCount n M) : Reduces FieldCount n M :=
  fun K m hl hs => h K m hl hs.frame

end Arithmetic.Stair
end Directions
