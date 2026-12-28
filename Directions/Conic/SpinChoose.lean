module

public import Directions.Conic.SpinSelect

/-!
# Prescribing the two-direction deficit in a dense polygon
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

theorem subset_by_slots (hQ : Regular Q) (i : ℕ) (hr : R⊆range Q.card) :
    ∃ P⊆Q, P.image (slot Q i)=R ∧ P.card=R.card := by
  let P := Q.filter fun x => slot Q i x∈R
  have hs : P⊆Q := filter_subset ..
  have he : P.image (slot Q i)=R := by
    apply Subset.antisymm (image_subset_iff.mpr (fun x hx => (mem_filter.mp hx).2))
    intro j hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ((slot_range hQ i).symm.subset (hr hj))
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hx,hj⟩)
  have ht := card_image_of_injOn ((slot_inj hQ i).mono (coe_subset.mpr hs))
  exact ⟨P,hs,he,ht.symm.trans (congrArg card he)⟩

theorem realized_polygon (hn : 5≤n) (hm : n≤m) (hl : m+3≤2*n) (hk : n+k≤m) :
    Realized n m (2*(k+1)) m := by
  obtain ⟨Q,F,a,b,f⟩ := obtain_scale (show 5≤m by omega)
  have hq := f.reg
  have hp : 0<m := f.pos
  have hc : Q.card=m := by rw [←card_image_of_injective Q F.injective,f.eq,card_roots hp]
  have hd := (dense_polygon hp (by omega : m+2<2*Q.card) f.eq.subset).2.1
  obtain ⟨R,hr,hR,he⟩ := layout (show k<n by omega) (by omega : n+k≤Q.card)
  obtain ⟨P,hs,hp',hc'⟩ := subset_by_slots hq 0 hr
  have ht := (image_mono F hs).trans_eq f.eq
  have hf : FitsOrder P m := ⟨_,ht⟩
  have hu := (dense_polygon hp (by omega : m+2<2*P.card) ht).2.1
  have hP : Regular P := ⟨hq.gen.mono hs,hq.sep.mono (coe_subset.mpr hs)⟩
  refine ⟨P,hc'.trans hR,hf.ellipse hp,hP.sep,hu,?_,(exact_iff (by omega)).mpr
    ⟨hp,hf,fun _ hj hx => hu ▸ hx.count hj⟩⟩
  have hL : slopeSet P=slopeSet Q := by
    rw [slopeSet,slopeSet,same_codes hs (hu.trans hd.symm)]
  have hv := exact_pair hq (hd.trans hc.symm) (i:=0) (by omega)
  rw [retained hP hq hs hL hv,hp',he]

end Turn

end Directions
