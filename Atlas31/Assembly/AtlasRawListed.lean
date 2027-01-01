/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Exceptional.ExtraMixBoard
public import Atlas31.Singleton.MiniCertRaw
public import Atlas31.Models.AtlasSingles

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Atlas

namespace Basis

/-! Convert each terminal singleton window to a catalogue entry by a
specified real change of basis. Both signs of every half-ray are allowed. -/

open Cert.Mixed.Extras (Scalar linear linear_equiv doubled_sub extend)

variable {d : ℕ} {a b x y : V}

def sameImage (d : ℕ) (a b x y : V) : Bool :=
  x.good && y.good &&
    (((Scalar.re a).mul d (Scalar.re x)).add
      ((Scalar.re b).mul d (Scalar.im x))).same (Scalar.re y) &&
    (((Scalar.im a).mul d (Scalar.re x)).add
      ((Scalar.im b).mul d (Scalar.im x))).same (Scalar.im y)

theorem sameImage_sound (ha : a.good = true) (hb : b.good = true)
    (h : sameImage d a b x y = true) :
    linear (a.eval d) (b.eval d) (x.eval d) = y.eval d := by
  simp only [sameImage, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hx,hy⟩,hr⟩,hi⟩ := h
  apply Complex.ext
  · exact (((Scalar.re_at d ha).mul (Scalar.re_at d hx)).add
      ((Scalar.re_at d hb).mul (Scalar.im_at d hx))).eq_of_same (Scalar.re_at d hy) hr
  exact (((Scalar.im_at d ha).mul (Scalar.re_at d hx)).add
    ((Scalar.im_at d hb).mul (Scalar.im_at d hx))).eq_of_same (Scalar.im_at d hy) hi

def equalUpToSign (d : ℕ) (a b x y : V) : Bool :=
  sameImage d a b x y || sameImage d a b x y.neg

theorem sign_sound (ha : a.good = true) (hb : b.good = true)
    (h : equalUpToSign d a b x y = true) :
    linear (a.eval d) (b.eval d) (x.eval d) = y.eval d ∨
    linear (a.eval d) (b.eval d) (x.eval d) = -y.eval d := by
  rcases Bool.or_eq_true_iff.mp h with h|h
  · exact Or.inl (sameImage_sound ha hb h)
  exact Or.inr ((sameImage_sound ha hb h).trans (V.neg_eval _ _))

def checkPair (p q : Spec) (a b : V) : Bool :=
  p.1 == q.1 && a.independent p.1 b &&
    (p.2.flatten.all fun x => q.2.flatten.any (equalUpToSign p.1 a b x)) &&
    (q.2.flatten.all fun y => p.2.flatten.any fun x => equalUpToSign p.1 a b x y)

theorem signed_equiv {p q : Spec} (a b : V) (h : checkPair p q a b = true) :
    ∃ F : PlaneMap, (model p).image F = model q := by
  simp only [checkPair,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨he,hd⟩,hf⟩,hg⟩ := h
  obtain ⟨F,hF,hx⟩ := linear_equiv (V.independent_sound hd)
  simp only [V.independent,Bool.and_eq_true] at hd
  refine ⟨F,?_⟩
  rw [model,model,points,points,doubled_image hF,←he]
  apply Subset.antisymm <;> apply doubled_sub
  · intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    obtain ⟨x,hx',rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
    obtain ⟨y,hy,hu⟩ := hf x hx'
    rw [hx]
    exact extend (List.mem_toFinset.mpr (List.mem_map.mpr ⟨y,hy,rfl⟩))
      (sign_sound hd.1.1 hd.1.2 hu)
  intro z hz
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
  obtain ⟨x,hx',hu⟩ := hg y hy
  apply extend (mem_image_of_mem F (List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hx',rfl⟩)))
  rw [hx]
  rcases sign_sound hd.1.1 hd.1.2 hu with h|h
  · exact Or.inl h.symm
  exact Or.inr (by rw [h,neg_neg])

end Basis

set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

open Directions.Critical.Atlas.Basis in
theorem raw_listed : ∀ q ∈ raw, Listed singles (model q) := by
  intro q hq
  simp only [raw,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨singles0, by simp [singles], signed_equiv (p:=raw0) (q:=singles0) ⟨-3,0,2,0,1⟩ ⟨0,0,1,0,1⟩ (by decide +kernel)⟩
  · exact ⟨singles2, by simp [singles], signed_equiv (p:=raw1) (q:=singles2) ⟨0,0,1,0,1⟩ ⟨-3,0,2,0,1⟩ (by decide +kernel)⟩
  · exact ⟨singles1, by simp [singles], signed_equiv (p:=raw2) (q:=singles1) ⟨-3,-1,1,1,2⟩ ⟨0,0,1,0,1⟩ (by decide +kernel)⟩
  · exact ⟨singles4, by simp [singles], signed_equiv (p:=raw3) (q:=singles4) ⟨0,0,1,0,1⟩ ⟨-3,0,2,0,1⟩ (by decide +kernel)⟩
  · exact ⟨singles5, by simp [singles], signed_equiv (p:=raw4) (q:=singles5) ⟨0,0,1,0,1⟩ ⟨-3,0,2,0,1⟩ (by decide +kernel)⟩
  · exact ⟨singles2, by simp [singles], signed_equiv (p:=raw5) (q:=singles2) ⟨0,0,1,0,1⟩ ⟨1,0,0,0,1⟩ (by decide +kernel)⟩
  · exact ⟨singles3, by simp [singles], signed_equiv (p:=raw6) (q:=singles3) ⟨0,0,1,0,1⟩ ⟨1,0,0,0,1⟩ (by decide +kernel)⟩
  · exact ⟨singles5, by simp [singles], signed_equiv (p:=raw7) (q:=singles5) ⟨0,0,1,0,1⟩ ⟨1,0,0,0,1⟩ (by decide +kernel)⟩
  · exact ⟨singles6, by simp [singles], signed_equiv (p:=raw8) (q:=singles6) ⟨0,0,1,0,1⟩ ⟨1,0,0,0,1⟩ (by decide +kernel)⟩
  · exact ⟨singles6, by simp [singles], signed_equiv (p:=raw9) (q:=singles6) ⟨0,0,1,0,1⟩ ⟨-1,0,1,0,1⟩ (by decide +kernel)⟩

end Atlas

end Directions.Critical
