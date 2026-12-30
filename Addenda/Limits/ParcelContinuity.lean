module

public import Addenda.Limits.ParcelDifference

/-!
# Divided differences of polynomial values have finite limits at colliding nodes
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Parcel

open scoped Classical
open Gauge Polynomial
variable {ι : Type} {S A B : Finset ι} {x y z u v : ι → ℂ} {i j k l : ι}
  {a b c d t : ℂ} {D E : Finset ℂ} {n m r : ℕ}
  {p q : ℂ[X]}
open Filter
open scoped Topology
variable {α : Type} {F : Filter α} {w : α → ι → ℂ}

structure Approach (S : Finset ι) (w : α → ι → ℂ) (z : ι → ℂ) (F : Filter α) : Prop where
  tend : ∀ i∈S, Tendsto (fun u => w u i) F (𝓝 (z i))
  sep : ∀ᶠ u in F, Set.InjOn (w u) ↑S

theorem Approach.subset (h : Approach S w z F) (hs : A ⊆ S) : Approach A w z F :=
  ⟨fun i hi => h.tend i (hs hi),h.sep.mono fun _ hu => hu.mono (coe_subset.mpr hs)⟩

def values (S : Finset ι) (p : ℂ[X]) (w : α → ι → ℂ) (u : α) :=
  diff S (w u) (fun i => p.eval (w u i))

theorem Approach.const (h : Approach S w z F) (a : ℂ) :
    ∃ b, Tendsto (values S (C a) w) F (𝓝 b) := by
  rcases S.eq_empty_or_nonempty with rfl|hs
  · exact ⟨0,by unfold values; simpa [diff] using
      (tendsto_const_nhds (f:=F) (x:=(0:ℂ)))⟩
  refine ⟨(C a).coeff (S.card-1),tendsto_const_nhds.congr' ?_⟩
  filter_upwards [h.sep] with u hu
  simp only [values,eval_C]
  exact (diff_const hu (card_pos.mpr hs) a).symm

theorem Approach.mul_linear (h : Approach S w z F) (hi : i∈S)
    (ha : Tendsto (values S p w) F (𝓝 a)) (hb : Tendsto (values (S.erase i) p w) F (𝓝 b))
    (c : ℂ) :
    Tendsto (values S ((X-C c)*p) w) F (𝓝 (b + (z i-c)*a)) := by
  apply (hb.add (((h.tend i hi).sub_const c).mul ha)).congr'
  filter_upwards [h.sep] with v hv
  simp only [values,eval_mul,eval_sub,eval_X,eval_C]
  exact (diff_factor hv hi _ c).symm

theorem converges (p : ℂ[X]) (h : Approach S w z F) :
    ∃ a, Tendsto (values S p w) F (𝓝 a) := by
  induction p using Polynomial.induction_on generalizing S with
  | C a => exact h.const a
  | add p q hp hq =>
    obtain ⟨a,ha⟩ := hp h
    obtain ⟨b,hb⟩ := hq h
    refine ⟨a+b,(ha.add hb).congr' ?_⟩
    exact Eventually.of_forall fun u => by simp only [values,eval_add,diff_add]
  | monomial n a ih =>
    rcases S.eq_empty_or_nonempty with rfl|⟨i,hi⟩
    · exact ⟨0,by unfold values; simpa [diff] using
        (tendsto_const_nhds (f:=F) (x:=(0:ℂ)))⟩
    obtain ⟨b,hb⟩ := ih h
    obtain ⟨c,hc⟩ := ih (h.subset (erase_subset i S))
    have ht := h.mul_linear hi hb hc 0
    rw [map_zero,sub_zero,show X*(C a * X^n)=C a*X^(n+1) by ring] at ht
    exact ⟨_,ht⟩

end Parcel

end Directions
