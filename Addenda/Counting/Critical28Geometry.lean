module

public import Addenda.Counting.Critical28All
public import Addenda.Counting.Corona28ReflectionLongCount

/-!
# All planar multiplicities below the unique maximizing template
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions
namespace Bands

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Petals Turn.Shapes
variable {P Q S T X Y : Finset ℂ} {F : PlaneMap} {h m n r k : ℕ}
    {x y z a b c u v t d : ℂ}

open Turn.Rim Corona
variable {L : ℕ} {G : PlaneMap}


namespace Critical

variable {A B C U V E W : Finset ℂ} {q p j : ℕ}

variable {D : Finset ℂ} {g : ℕ}

variable {e i l : ℕ} {o f : Bool}

def score (k h n : ℕ) (w : ℕ × Bool) :=
  if w.2=true ∧ w.1=2 then longCount k h n
  else w.1*Bands.turns (k*h) h n/(if w.2=true then 4 else 2)

def planarScores (k h n : ℕ) :=
  insert 0 ((smaller k).image (score k h n))

theorem fibre_score (ht : UnitSet T) (hr : RigidChoice T) (hh : 0<h) (hk : 2≤k)
    (he : 2*k=T.card+1) (hn : large n T.card) (hw : T.card*h+7≤2*n)
    (hs : ¬Punctured T k) (hl : n≤k*h) :
    (Bands.fibre T h n).ncard=score k h n ((catalogue T).card,mirror T) := by
  simp only [score,mirror_yes]
  split
  next h =>
    obtain ⟨hm,hc⟩ := h
    have ho : Odd T.card := ⟨k-1,by omega⟩
    obtain ⟨X,hX⟩ := card_pos.mp (by omega : 0<(catalogue T).card)
    have hu := (in_catalogue ht ho).mp hX
    have hx : X.card=k := by have := hu.width;omega
    have hd : ¬Punctured T X.card := by rwa [hx]
    have hg := (reflection_criterion ht hu hr (by omega) hd hm).mpr hc
    have hL := ((reflected_iff_long hu hr (by omega) hd).mp hg).test hu (by omega)
    rw [hx] at hL
    exact affine_long ht hr hh he hn hw hs hl hL
  next h =>
    have hf (X : Finset ℂ) (s : Solution X T) : ¬LongRun X := by
      intro hL
      have ht' := reflected_support s (long_reflected hL)
      have hx : X.card=k := by have := s.width;omega
      have hg := hL.test s (by omega)
      rw [hx] at hg
      exact h ⟨ht',hg.count ht hr he (by omega)⟩
    rw [←affine_exact ht hr hh he hn hw hs (by omega) hf,
      Nat.mul_div_cancel _ (show 0<(if Reflected T then (4:ℕ) else 2) by split <;> decide)]

theorem fixed_score (ht : UnitSet T) (hr : RigidChoice T) (hh : 0<h) (hk : 2≤k)
    (he : 2*k=T.card+1) (hn : large n T.card) (hw : T.card*h+7≤2*n)
    (hs : ¬Punctured T k) (hl : n≤k*h) :
    (realizations (Palette h T) n).ncard=score k h n (count T,mirror T) := by
  rw [count_correct ht hr ⟨k-1,by omega⟩]
  exact fibre_score ht hr hh hk he hn hw hs hl

theorem planar_exact (hh : 0<h) (hk : 3≤k) (hn : large n (2*k-1))
    (hw : (2*k-1)*h+7≤2*n) (hl : n≤k*h) :
    p∈planarScores k h n ↔
      ∃ D : Finset ℂ, UnitSet D ∧ Exact D h ∧ D.card=(2*k-1)*h ∧
        ¬GridForm D k h ∧ (realizations D n).ncard=p := by
  rw [planarScores,mem_insert,mem_image]
  have ha (T : Finset ℂ) (ht : UnitSet T) (hr : RigidChoice T) (he : 2*k=T.card+1)
      (hs : ¬Punctured T k) : UnitSet (Palette h T) ∧ Exact (Palette h T) h ∧
        (Palette h T).card=(2*k-1)*h ∧ ¬GridForm (Palette h T) k h := by
    refine ⟨?_,palette_exact hh ht hr,by rw [palette_size hh ht,show 2*k-1=T.card by omega],
      mt (grid_iff (by omega) hh ht).mp hs⟩
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    rw [norm_neg,ht.lifted hh _ hy]
  constructor
  · rintro (rfl|⟨⟨c,b⟩,hb,rfl⟩)
    · obtain ⟨T,ht,hr,he,hz⟩ := zero_example hk
      have hs : ¬Punctured T k := (below ht hr he hk).mp (by
        rw [hz];exact primitive_positive (by omega))
      obtain ⟨hu,hg,hc,hs'⟩ := ha _ ht hr he hs
      refine ⟨_,hu,hg,hc,hs',?_⟩
      rw [show 2*k-1=T.card by omega] at hn hw
      change (Bands.fibre T h n).ncard=0
      have := upper ht hr hh he hn hw hs
      rw [hz,zero_mul] at this
      omega
    obtain ⟨T,ht,hr,he,hs,hc,_,hf⟩ := (smaller_exact hk).mp hb
    obtain ⟨hu,hg,hd,hs'⟩ := ha _ ht hr he hs
    refine ⟨_,hu,hg,hd,hs',?_⟩
    rw [show 2*k-1=T.card by omega] at hn hw
    rw [←hc,←hf]
    exact fibre_score ht hr hh (by omega : 2≤k) he hn hw hs hl
  rintro ⟨D,hd,hg,hm,hs,rfl⟩
  obtain ⟨T,ht,hr,rfl,hc⟩ := quotient_label hd hh hg (by
    rw [hm];exact Nat.mul_pos (by omega) hh)
  have he := Nat.mul_right_cancel hh (hm.symm.trans hc)
  rw [grid_iff (by omega) hh ht] at hs
  rw [he] at hn hw
  by_cases hz : (catalogue T).card=0
  · have hu := upper ht hr hh (by omega : 2*k=T.card+1) hn hw hs
    rw [hz,zero_mul] at hu
    left
    change (Bands.fibre T h n).ncard=0
    omega
  exact Or.inr ⟨_,(smaller_exact hk).mpr ⟨_,ht,hr,by omega,hs,rfl,by omega,rfl⟩,
    (fibre_score ht hr hh (by omega : 2≤k) (by omega) hn hw hs hl).symm⟩


end Critical

end Bands
end Directions
