module

public import Addenda.Counting.Critical28Branches

/-!
# Two pinned reflection records on a half-full circle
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

variable {𝓑 : Finset (Finset ℂ)}

theorem Alone.erase (f : Alone A b) :
    b^2∉(A.erase b)*(A.erase b) := by
  intro h
  obtain ⟨x,hx,y,hy,he⟩ := mem_mul.mp h
  rw [pow_two] at he
  exact (mem_erase.mp hx).1 (f.2 _ (mem_erase.mp hx).2 _ (mem_erase.mp hy).2 he)

theorem Alone.neg_out (f : Alone A b) (hn : b≠0) : -b∉A := by
  intro h
  have he := f.2 (-b) h _ h (neg_mul_neg ..)
  exact hn (by linear_combination -he / 2)

theorem Alone.record (f : Alone A b) (s : Solution A T)
    (hk : 0<k) (hc : A.card=k) (hs : Narrow T k)
    (hd : d∈layer (2*k) (b^2)) (hm : d∉T) :
    Record (layer (2*k) b) {b,-b} {b,d/b} (b^2) d (A.erase b) := by
  have hb := s.unit _ f.1
  have hn := unit_ne hb
  have hp : 0<2*k := by omega
  have hq := pow_ne_zero 2 hn
  have hd' := unit_ne (layer_unit hp (show ‖b^2‖=1 by rw [norm_pow,hb,one_pow]) hd)
  have h₁ := s.into_layer hp hs f.1
  have hw := h₁ f.1
  have h₂ := (erase_subset b _).trans h₁
  have h₃ : d/b∉A := by
    intro hz
    exact hm (s.labels.subset (mem_mul.mpr ⟨_,hz,_,f.1,div_mul_cancel₀ _ hn⟩))
  have hd'' : d∉A.erase b*A.erase b := by
    intro h
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp h
    exact hm (s.labels.subset (mul_mem_mul (mem_erase.mp hx).2 (mem_erase.mp hy).2))
  have hu : UnitSet (layer (2*k) b) := fun _ hx => layer_unit hp hb hx
  have sz (a : ℂ) (ha : a∈layer (2*k) (b^2)) (hal : a≠0)
      (hao : a∉A.erase b*A.erase b) :
      (Bands.defect (layer (2*k) b) (A.erase b) a).card=2 := by
    rw [defect_size hu h₂ hal (square_layer hp hn ha) hao,
      card_layer hp hn,card_erase_of_mem f.1,hc]
    omega
  refine ⟨h₂,f.erase,hd'',?_,?_⟩
  · have hne : b≠-b := fun h => f.neg_out hn (by rw [←h];exact f.1)
    have hsub : {b,-b} ⊆ Bands.defect (layer (2*k) b) (A.erase b) (b^2) := by
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl
      · rw [defect_bit hq hw,pow_two,mul_div_cancel_left₀ _ hn]
        simp
      have hw' : -b∈layer (2*k) b :=
        (mem_layer hp hn).mpr ((even_two_mul k).neg_pow b)
      have hv : -b∉A.erase b := fun h => f.neg_out hn (mem_erase.mp h).2
      rw [defect_bit hq hw',div_neg_eq_neg_div,pow_two,mul_div_cancel_left₀ _ hn]
      exact ⟨hv,hv⟩
    exact (eq_of_subset_of_card_le hsub (by
      rw [sz _ ((mem_layer hp hq).mpr rfl) hq f.erase,card_pair hne])).symm
  have hne : b≠d/b := fun h => h₃ (by rw [←h];exact f.1)
  have hv : d/b∉A.erase b := fun h => h₃ (mem_erase.mp h).2
  have hsub : {b,d/b} ⊆ Bands.defect (layer (2*k) b) (A.erase b) d := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact (defect_bit hd' hw).mpr ⟨notMem_erase _ _,hv⟩
    rw [defect_bit hd' (square_layer hp hn hd _ hw),div_div_cancel₀ hd']
    exact ⟨hv,notMem_erase _ _⟩
  exact (eq_of_subset_of_card_le hsub (by rw [sz d hd hd' hd'',card_pair hne])).symm

end Critical

end Bands
end Directions
