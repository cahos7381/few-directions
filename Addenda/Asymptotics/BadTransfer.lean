module

public import Addenda.Asymptotics.BadCount
public import Addenda.Asymptotics.BadVertex

/-!
# Passing to one fewer direction preserves every free six-point count
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners Trim LinearBound
open scoped Classical

namespace Tangencies

open Atoms Frequency
variable {O P A B X Y : Finset ℂ} {h n m k j d K : ℕ} {S T : Finset Mark}
variable {p q u v r x y z t w : ℂ} {a b c : Mark} {W : ℂ → ℕ}

theorem draw (hh : 40 < h) (hv : Even h) (hm : m ∈ Spectrum.variants h) :
    ∃ P, innerPoints P = ∅ ∧ affineClass P ∈ Spectrum.classes (h+2) 4 m := by
  obtain ⟨u,a,hp,rfl⟩ := Spectrum.witness hh hv hm
  rw [Spectrum.full a]
  obtain ⟨t,_,ht,hd⟩ := convex hh hv a.nz hp
  exact ⟨_,ht,hd⟩

theorem large_set (hh : 40 < h) (hv : Even h) (hm : m ∈ Spectrum.variants h)
    (hne : m ≠ Spectrum.floorCount h) :
    ∃ S : Finset (Set (Finset ℂ)), (S : Set _) ⊆ Spectrum.classes (h+2) 4 m ∧
      S.Nonempty ∧ h ≤ 2*S.card+capB h := by
  obtain ⟨u,a,hp,rfl⟩ := Spectrum.witness hh hv hm
  rw [Spectrum.full a] at hne ⊢
  have ht := cardinal (by omega) hv a.nz hp
  have hb := bound a hp (by omega)
  obtain ⟨t,ht',_⟩ := convex hh hv a.nz hp
  exact ⟨family h u,included hh hv a.nz hp,⟨_,mem_image_of_mem _ ht'⟩,by omega⟩

theorem finite (hn : 55002 ≤ n) (hv : Even n) (hm : m ∈ Spectrum.variants (n-2))
    (hne : m ≠ Spectrum.floorCount (n-2)) (ht : m ≠ Triple.value (n-2)) :
    (Spectrum.classes n 4 m).Finite ∧ 0 < (Spectrum.classes n 4 m).ncard ∧
    n-2 ≤ 2*(Spectrum.classes n 4 m).ncard + capB (n-2) := by
  have hf : (Spectrum.classes n 4 m).Finite :=
    Spectrum.finite hn (by decide) (by simp [Spectrum.allowed,Spectrum.highLow,hne,ht])
  have he : Even (n-2) := by rw [Nat.even_iff] at hv ⊢;omega
  obtain ⟨S,hS,hs,hl⟩ := large_set (by omega) he hm hne
  rw [Nat.sub_add_cancel (by omega)] at hS
  have ha := Set.ncard_le_ncard hS hf
  rw [Set.ncard_coe_finset] at ha
  exact ⟨hf,lt_of_lt_of_le (card_pos.mpr hs) ha,by omega⟩

theorem none (hn : 55002 ≤ n) (hd : 5 ≤ d) (ht : m ≠ Triple.value (n-2)) :
    Spectrum.classes n d m = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro D ⟨P,A,rfl,hg,hl,hs,hq,hc,he,rfl,_⟩
  exact ht (direction_six_extremal hn hg (by omega) hs hq hc he).2.2.1

end Tangencies

end Trace

end Directions
