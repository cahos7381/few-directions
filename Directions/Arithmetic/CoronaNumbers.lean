module

public import Directions.Arithmetic.CoronaOdd

/-!
# The arithmetic of an exceptional layer in a least containing polygon
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Critical

open scoped Classical Pointwise
open Wiring Turn Phase Signed Turn.Petals Turn.Shapes
variable {P Q S V R : Finset ℂ} {F L : PlaneMap}
    {A B C X Y H U W T : Finset ℂˣ} {x y z p q a b c d w v t u : ℂˣ}
    {g α β : ℂ} {i j k l h n m N r : ℕ}


/-- All diagonal labels are already present. -/
def FullBranch (n N : ℕ) :=
  ∃ h k, 2≤k ∧ 4≤h ∧ (2*k-1)*h+4=2*n ∧ h∣N

/-- Exactly two diagonal labels are absent. -/
def TwinBranch (n N : ℕ) :=
  Even n ∨ ∃ h k, 1≤k ∧ Even h ∧ (2*k-1)*h+2=2*n ∧ h∣N ∧
    (k=1 → N=h) ∧ ∃ d, 1<d ∧ Odd d ∧ d∣h

def Feasible (n N : ℕ) :=
  N+4=2*n ∨ (2*n≤N+2 ∧ Even N ∧ (FullBranch n N ∨ TwinBranch n N))

namespace Shell
variable (s : Shell A H X)
include s

theorem lower : 1≤(phases H.card A).card := by
  exact card_pos.mpr (s.nonempty.image _)

theorem contained (h₁ : 1∈A) : H⊆A*A :=
  (subset_mul_right H (show (1:ℂˣ)∈A*A from by simpa using mul_mem_mul h₁ h₁)).trans
    s.stable.subset

theorem singleton (h₁ : 1∈A) (he : (phases H.card A).card=1) : A⊆H := by
  have ht := s.toCompletion.size
  rw [he,one_mul] at ht
  have hh : H⊆X := by rw [s.fill];exact subset_mul_right H h₁
  exact s.contain.trans (eq_of_subset_of_card_le hh ht.le).symm.subset

theorem small_even (he : H.card=2) : Even A.card := by
  have h := s.factor
  have hl := s.lower
  rw [he] at h hl
  have := s.size_full
  rw [Nat.even_iff]
  omega

theorem ambient (h₁ : 1∈A) (he : P.image F=coords A) (hn : 5≤P.card)
    (hN : 0<N) (hf : FitsOrder P N) : H.card∣N ∧ 2*A.card≤N+2 := by
  have hu : UnitSet (P.image F) := by rw [he];exact s.unit
  have hs := hf.normal hN hn hu (he.symm.subset (mem_coords.mpr h₁))
  rw [he] at hs
  have hl : coords (A*A)⊆roots N := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp hw
    exact mul_mem_roots hN (hs (mem_coords.mpr hx)) (hs (mem_coords.mpr hy))
  have hh := (coords_mono (s.contained h₁)).trans hl
  rw [s.group.coords_eq_roots] at hh
  have hp : IsPrimitiveRoot (cexp (2*Real.pi*Complex.I/H.card)) H.card :=
    isPrimitiveRoot_exp _ s.positive.ne'
  have hl' := card_le_card hl
  rw [card_coords,card_roots hN] at hl'
  exact ⟨hp.dvd_of_pow_eq_one _ ((mem_roots hN).mp
    (hh ((mem_roots s.positive).mpr hp.pow_eq_one))),by have := s.size_full;omega⟩

theorem necessary (h₁ : 1∈A) (he : P.image F=coords A) (hn : 5≤P.card)
    (hf : ExactOrder P N) : Feasible A.card N := by
  obtain ⟨hd,hb⟩ := s.ambient h₁ he hn hf.1 hf.fits
  refine Or.inr ⟨hb,s.even.trans_dvd hd,.inr ?_⟩
  rcases (show 2≤H.card by have := s.gap_exact;omega).eq_or_lt with hh|hh
  · exact Or.inl (s.small_even hh.symm)
  refine Or.inr ⟨_,_,s.lower,s.even,by rw [←s.factor,s.size_full],hd,?_,s.odd_factor hh⟩
  intro hv
  apply le_antisymm _ (Nat.le_of_dvd hf.1 hd)
  refine hf.min s.positive ⟨F,?_⟩
  rw [he,←s.group.coords_eq_roots]
  exact coords_mono (s.singleton h₁ hv)

end Shell

theorem full_necessary (f : Frame P F A H X) (hn : 5≤P.card)
    (hm : (lines P).card+4=2*P.card) (he : ExactOrder P N) : Feasible P.card N := by
  obtain ⟨-,hk,-,hh,hc⟩ := f.counts
  obtain ⟨hd,hb⟩ := f.order hn he.1 he.fits
  have hv : Even H.card := ⟨X.card-A.card+2,by omega⟩
  exact .inr ⟨by omega,hv.trans_dvd hd,.inl ⟨_,_,hk,by omega,by rw [←hh,hm],hd⟩⟩

theorem dichotomy (he : OnEllipse P) (hn : 5≤P.card)
    (hm : (lines P).card+4=2*P.card) (hf : ¬FitsOrder P (lines P).card) :
    ∃ (F : PlaneMap) (A H X : Finset ℂˣ), P.image F=coords A ∧ 1∈A ∧ (Frame P F A H X ∨ Shell A H X) := by
  obtain ⟨F,A,hF,hu,h₁⟩ := as_circle he (by omega)
  have ha : P.card=A.card := by
    rw [←card_image_of_injective P F.injective,hF,card_coords]
  have hl : (lines P).card=(restricted A).card := by
    rw [card_lines,←card_codes_affine F,hF,card_codes_units hu]
  refine ⟨F,A,(A*A).mulStabilizer,A*(A*A).mulStabilizer,hF,h₁,?_⟩
  rcases (missing A).eq_empty_or_nonempty with h|h
  · have hw : A*A=restricted A :=
      Subset.antisymm (sdiff_eq_empty_iff_subset.mp h) (restricted_subset _)
    exact .inl ⟨⟨⟨1,h₁⟩,rfl,rfl,by rw [hw];omega⟩,hF,hu,h₁,hw,hf⟩
  exact .inr (EdgeCase.shell ⟨hu,by omega,h⟩)

theorem necessary (hn : 5≤P.card) (hm : (lines P).card+4=2*P.card)
    (he : ExactOrder P N) : Feasible P.card N := by
  rcases (he.fits.count he.1).eq_or_lt with h|h
  · exact .inl (by omega)
  have hf : ¬FitsOrder P (lines P).card := fun hx => h.not_ge (he.min (by omega) hx)
  obtain ⟨F,A,H,X,hF,h₁,f|s⟩ := dichotomy (he.fits.ellipse he.1) hn hm hf
  · exact full_necessary f hn hm he
  have ha : P.card=A.card := by
    rw [←card_image_of_injective P F.injective,hF,card_coords]
  rw [ha]
  exact s.necessary h₁ hF hn he

end Turn.Critical

end Directions
