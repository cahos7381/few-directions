/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Index.MarkMoment
public import Atlas31.Assembly.AtlasRawListed

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Atlas

namespace Marks

/-! The certificate for the upper bound lists a few linear automorphisms.
Each half-list point must be the image up to sign of a marked point. -/

open Directions.Critical.Atlas.Basis
open Cert.Mixed.Extras (linear_equiv doubled_sub extend)

abbrev Frame := V × V

def acts (q : Spec) (m : Frame) : Bool :=
  m.1.independent q.1 m.2 &&
    q.2.flatten.all fun x => q.2.flatten.any (equalUpToSign q.1 m.1 m.2 x)

def key (q : Spec) (v : V) := pointOrbit (model q) (v.eval q.1)

variable {q : Spec} {m : Frame} {x y : V} {A : List V} {B : List Frame}

theorem acts_sound (hm : acts q m = true)
    (h : equalUpToSign q.1 m.1 m.2 x y = true) : key q x = key q y := by
  simp only [acts,Bool.and_eq_true,List.all_eq_true,List.any_eq_true] at hm
  obtain ⟨hd,hg⟩ := hm
  obtain ⟨F,hF,hx⟩ := linear_equiv (V.independent_sound hd)
  simp only [V.independent,Bool.and_eq_true] at hd
  have he : (model q).image F = model q := by
    apply eq_of_subset_of_card_le _ (by rw [card_image_of_injective _ F.injective])
    rw [model,points,doubled_image hF]
    apply doubled_sub
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
    obtain ⟨u,hu,hm⟩ := hg v hv
    rw [hx]
    exact extend (List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,rfl⟩))
      (sign_sound hd.1.1 hd.1.2 hm)
  rcases sign_sound hd.1.1 hd.1.2 h with h|h
  · exact pointOrbit_eq.mpr ⟨F,he,(hx _).trans h⟩
  exact (pointOrbit_eq.mpr ⟨F,he,(hx _).trans h⟩).trans (opposite q _).symm

def origin : V := ⟨0,0,0,0,1⟩

theorem origin_eval (d : ℕ) : origin.eval d = 0 := by
  apply Complex.ext <;> simp [origin,V.eval]

def covers (q : Spec) (A : List V) (B : List Frame) : Bool :=
  (A.all fun x => decide (x ∈ q.2.flatten)) &&
  (B.all (acts q)) &&
  (q.2.flatten.all fun y => decide (y ∈ A) ||
    A.any fun x => B.any fun m => equalUpToSign q.1 m.1 m.2 x y)

theorem covers_sound (h : covers q A B = true) :
    (model q).image (pointOrbit (model q)) = ((origin::A).map (key q)).toFinset := by
  simp only [covers,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,List.any_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨ha,hb⟩,hc⟩ := h
  have hf (w : ℂ) (hw : w ∈ (q.2.flatten.map (V.eval q.1)).toFinset) :
      pointOrbit (model q) w ∈ ((origin::A).map (key q)).toFinset := by
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
    apply List.mem_toFinset.mpr
    rcases hc v hv with hm|⟨x,hx,m,hm,he⟩
    · exact List.mem_map.mpr ⟨v,List.mem_cons_of_mem _ hm,rfl⟩
    exact List.mem_map.mpr ⟨x,List.mem_cons_of_mem _ hx,acts_sound (hb m hm) he⟩
  ext s
  constructor
  · intro hs
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hs
    rcases mem_insert.mp hz with rfl|hz
    · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨origin,List.mem_cons_self,by
        rw [key,origin_eval]⟩)
    rcases mem_union.mp hz with hz|hz
    · exact hf _ hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    rw [←opposite q w]
    exact hf w hw
  intro hs
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
  apply mem_image_of_mem (pointOrbit (model q)) (a := x.eval q.1)
  rcases List.mem_cons.mp hx with rfl|hx
  · rw [origin_eval]
    exact mem_insert_self ..
  exact V.in_model (ha x hx)

end Marks

end Atlas

end Directions.Critical
