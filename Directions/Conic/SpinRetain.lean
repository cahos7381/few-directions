module

public import Directions.Conic.SpinComplete

/-!
# Retaining vertices of the full projection path
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn

open scoped Classical Pointwise
open Wiring Wiring.Local Grid
variable {P Q V X S : Finset ℂ} {A : Finset ℂˣ} {s t v u : ℂˣ}
variable {x y z g p q w : ℂ} {a b c : ℝ} {i j k n m h r l : ℕ} {F G L : PlaneMap}
variable {R B : Finset ℕ} {b₀ a₀ : ℂ × ℂ} {H J : ℕ}
variable {σ : ℂ → ℕ}

theorem chain_sub (hP : Regular P) (hQ : Regular Q) (hp : P⊆Q) (hs : slopeSet P=slopeSet Q)
    (i : ℕ) : chain P i⊆chain Q i := by
  rintro ⟨x,y⟩ he
  have ht {j : ℕ} (e : Edge P j x y) : Edge Q j x y :=
    ⟨hp e.fst,hp e.snd,e.ne,by rw [tick,←hs];exact e.at_tick⟩
  exact (chain_iff hQ).mpr (((chain_iff hP).mp he).imp ht ht)

theorem gaps_keep (hP : Regular P) (hQ : Regular Q) (hp : P⊆Q) (hs : slopeSet P=slopeSet Q)
    (hv : vacancies Q i=2) :
    gaps P i (slot Q i)=consecutive (P.image (slot Q i)) := by
  refine Subset.antisymm (gaps_sub hP _ _) ?_
  intro j hj
  have ht : j∈gaps Q i (slot Q i) := by
    rw [gap_all hQ hv]
    exact mem_filter.mpr ⟨image_mono _ hp (mem_filter.mp hj).1,image_mono _ hp (mem_filter.mp hj).2⟩
  obtain ⟨x,y,h,hx,hy⟩ := mem_gaps.mp ht
  obtain ⟨hu,hv⟩ := chain_vertices hQ h
  obtain ⟨u,hu',he⟩ := mem_image.mp (mem_filter.mp hj).1
  obtain ⟨v,hv',he'⟩ := mem_image.mp (mem_filter.mp hj).2
  have hx' := slot_inj hQ i (hp hu') hu (he.trans hx.symm)
  have hy' := slot_inj hQ i (hp hv') hv (he'.trans hy.symm)
  have hm {l} (hc : Edge Q l x y) : Edge P l x y :=
    ⟨hx' ▸ hu',hy' ▸ hv',hc.ne,by rw [tick,hs];exact hc.at_tick⟩
  exact mem_gaps.mpr ⟨_,_,(chain_iff hP).mpr (((chain_iff hQ).mp h).imp hm hm),hx,hy⟩

def ends (R : Finset ℕ) := R.filter fun j => j+1∉R

theorem retained (hP : Regular P) (hQ : Regular Q) (hp : P⊆Q) (hs : slopeSet P=slopeSet Q)
    (hv : vacancies Q i=2) : vacancies P i=2*(ends (P.image (slot Q i))).card := by
  have ht := forward_tally hP (show Ruler P i (slot Q i) from
    fun _ _ he => ruler hQ i (chain_sub hP hQ hp hs i he))
  have hi := (slot_inj hQ i).mono (coe_subset.mpr hp)
  rw [←gaps_count hP hi,gaps_keep hP hQ hp hs hv] at ht
  have hc := card_filter_add_card_filter_not (s:=P.image (slot Q i))
    (fun j => j+1∈P.image (slot Q i))
  change (consecutive _).card+(ends _).card=(P.image _).card at hc
  rw [card_image_of_injOn hi] at hc
  omega

end Turn

end Directions
