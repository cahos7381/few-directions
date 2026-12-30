module

public import Addenda.Angles.Grid28Family

/-!
# Counting circular samples in each symmetry type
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


namespace LatticeGrid

variable {A V U B : Finset ℂ} {q j : ℕ}

variable {o : Bool} {Z : Set (Finset ℂ)}

theorem parents_of (hx : X∈parents k d o) (hz : Z∈sampleClasses X h n)
    (hk : 0<k) (hd : d^k= -1) (hh : 0<h) (hn : 5≤n) (hl : 5≤k*h)
    (hw : (2*k-1)*h<2*n) :
    ((parents k d o).filter fun Y => Z∈sampleClasses Y h n)=mates d X := by
  obtain ⟨s,hr,hf⟩ := (is_parent hk hd).mp hx
  have hu := ((solution_hole hk hd).mpr ⟨s,hr⟩).unit
  have hx' := (mem_filter.mp hx).1
  ext Y
  rw [mem_filter]
  constructor
  · rintro ⟨hy,hz'⟩
    obtain ⟨t,hr',-⟩ := (is_parent hk hd).mp hy
    have hv := ((solution_hole hk hd).mpr ⟨t,hr'⟩).unit
    exact (mates_iff hk hd hh hl hx').mpr ⟨(mem_filter.mp hy).1,overlap hu hv hh hn
      (by rwa [s.size]) (by rwa [s.size]) (by rwa [t.size]) hz hz'⟩
  intro hy
  obtain ⟨hy',he⟩ := (mates_iff hk hd hh hl hx').mp hy
  obtain ⟨t,hr'⟩ := (mem_one_hole hk hd).mp hy'
  have hv := ((solution_hole hk hd).mpr ⟨t,hr'⟩).unit
  exact ⟨mem_filter.mpr ⟨hy',(types s t hy).trans hf⟩,
    (samples_follow hu hv hh (by rwa [s.size]) he).subset hz⟩

theorem double {ι α : Type*} [DecidableEq α] {I : Finset ι} {W : ι → Finset α}
    {a b : ℕ} (hs : ∀ i∈I, (W i).card=a)
    (ht : ∀ z∈I.biUnion W, (I.filter fun i => z∈W i).card=b) :
    (I.biUnion W).card*b=I.card*a := by
  let J := I.biUnion W
  have hi (i : ι) (h : i∈I) : J.filter (·∈W i)=W i := by
    ext z
    rw [mem_filter]
    exact and_iff_right_of_imp (fun he => mem_biUnion.mpr ⟨_,h,he⟩)
  calc
    _ = ∑ z∈J, (I.filter fun i => z∈W i).card := by
      rw [sum_congr rfl ht,sum_const,smul_eq_mul]
    _ = ∑ i∈I, (J.filter (·∈W i)).card := by
      simp only [Finset.card_filter]
      exact sum_comm
    _ = _ := by
      rw [sum_congr rfl (show ∀ i∈I, (J.filter (·∈W i)).card=a from
        fun i h => (congrArg Finset.card (hi i h)).trans (hs i h)),sum_const,smul_eq_mul]

theorem family_count (hk : 0<k) (hd : d^k= -1) (hh : 5≤h) (hn : 5≤n)
    (hl : 5≤k*h) (hw : (2*k-1)*h<2*n) (o : Bool) :
    (children (parents k d o) h n).card*(if o=true then 2 else 4)=
      (parents k d o).card*(if o=true then longCount k h n else turns (k*h) h n) := by
  apply double
  · intro X hx
    obtain ⟨s,hr,hf⟩ := (is_parent hk hd).mp hx
    split
    next ho => exact reflected_count s hr (hf.mpr ho) hh hn hw
    next ho =>
      have hu := ((solution_hole hk hd).mpr ⟨s,hr⟩).unit
      have hv := mt (reflection_iff s hr).mp (mt hf.mp ho)
      rw [nonreflected_count hu hr hv (by omega) hn (by rwa [s.size]),s.size]
  intro Z hz
  obtain ⟨X,hx,hz⟩ := mem_biUnion.mp hz
  rw [parents_of hx hz hk hd (by omega) hn hl hw]
  exact mates_count hx hk hd

end LatticeGrid

end Bands
end Directions
