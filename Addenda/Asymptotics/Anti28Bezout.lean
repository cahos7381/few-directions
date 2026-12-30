module

public import Addenda.Asymptotics.Anti28Sample

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Directions.Anti


open MvPolynomial
namespace Plane

variable {ι : Type*} {p : ι → V} {S : Finset ι}
variable {a b c : ℕ} {A B : Ring3}

def addition (ha : A.IsHomogeneous a) (hb : B.IsHomogeneous b) (c : ℕ) :
    (↥(HSpace (b+c)) × ↥(HSpace (a+c))) →ₗ[ℝ] ↥(HSpace (a+b+c)) where
  toFun Z := ⟨A * Z.1.val - B * Z.2.val,by
    have h₁ : (A*Z.1.val).IsHomogeneous (a+b+c) := by
      rw [add_assoc]; exact ha.mul Z.1.property
    have h₂ : (B*Z.2.val).IsHomogeneous (a+b+c) := by
      rw [add_comm a b,add_assoc]; exact hb.mul Z.2.property
    exact h₁.sub h₂⟩
  map_add' F G := by apply Subtype.ext; simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add]; ring
  map_smul' k F := by
    apply Subtype.ext
    simp [Algebra.smul_def]
    ring

def syzygy (ha : A.IsHomogeneous a) (hb : B.IsHomogeneous b) (c : ℕ) :
    ↥(HSpace c) →ₗ[ℝ] (↥(HSpace (b+c)) × ↥(HSpace (a+c))) where
  toFun Z := (⟨B*Z.val,hb.mul Z.property⟩,⟨A*Z.val,ha.mul Z.property⟩)
  map_add' F G := by
    apply Prod.ext <;> apply Subtype.ext <;> simp [mul_add]
  map_smul' k F := by
    apply Prod.ext <;> apply Subtype.ext <;> simp [Algebra.smul_def] <;> ring

theorem syzygy_inclusion (ha : A.IsHomogeneous a) (hb : B.IsHomogeneous b) (c : ℕ)
    (hp : Prime A) (hn : ¬A∣B) :
    LinearMap.ker (addition ha hb c) ≤ LinearMap.range (syzygy ha hb c) := by
  intro Z hZ
  have he : A * Z.1.val = B * Z.2.val := by
    have he := congrArg Subtype.val (LinearMap.mem_ker.mp hZ)
    exact sub_eq_zero.mp he
  have hd : A ∣ B * Z.2.val := by rw [← he]; exact dvd_mul_right _ _
  obtain ⟨W,hW,hw⟩ := quotient ha hp.ne_zero
    (show IsHomogeneous Z.2.val (a+c) from Z.2.property) ((hp.dvd_or_dvd hd).resolve_left hn)
  have hv : Z.1.val = B * W := by
    apply mul_left_cancel₀ hp.ne_zero
    rw [he,hw,mul_left_comm]
  exact ⟨⟨W,hW⟩,Prod.ext (Subtype.ext hv.symm) (Subtype.ext hw.symm)⟩

theorem vanishing_inclusion (ha : A.IsHomogeneous a) (hb : B.IsHomogeneous b)
    (hu : ∀ i∈S, eval (p i) A=0) (hv : ∀ i∈S, eval (p i) B=0) :
    LinearMap.range (addition ha hb S.card) ≤ LinearMap.ker (sample p S (a+b+S.card)) := by
  rintro _ ⟨Z,rfl⟩
  apply LinearMap.mem_ker.mpr
  funext i
  change eval (p i) (A*Z.1.val - B*Z.2.val) = 0
  simp only [map_sub,map_mul,hu i i.property,hv i i.property,zero_mul,sub_zero]

/-- The finite projective Bézout estimate, obtained by two rank-nullity
calculations. The points need not be all of the common zeroes. -/
theorem bezout (hg : NoThree p) (hs : 3 ≤ S.card)
    (ha : A.IsHomogeneous a) (hb : B.IsHomogeneous b)
    (hp : Prime A) (hn : ¬A∣B)
    (hu : ∀ i∈S, eval (p i) A=0) (hv : ∀ i∈S, eval (p i) B=0) :
    S.card ≤ a*b := by
  let Hfinite (k : ℕ) : Module.Finite ℝ ↥(HSpace k) := finite_HSpace k
  have h₁ := (Submodule.finrank_mono (syzygy_inclusion ha hb S.card hp hn)).trans
    (syzygy ha hb S.card).finrank_range_le
  have h₂ := Submodule.finrank_mono (vanishing_inclusion ha hb hu hv)
  have h₃ := (addition ha hb S.card).finrank_range_add_finrank_ker
  rw [Module.finrank_prod] at h₃
  have h₄ := (sample p S (a+b+S.card)).finrank_range_add_finrank_ker
  rw [rank_sample hg hs] at h₄
  have h₅ := rank_identity a b S.card
  omega

theorem divide_of_vanish (hg : NoThree p) (hs : 3 ≤ S.card)
    (ha : A.IsHomogeneous a) (hp : Prime A) (hu : ∀ i∈S, eval (p i) A=0)
    {f : V → ℝ} (hf : Form b f) (hc : a*b < S.card)
    (hz : ∀ i∈S, f (p i)=0) :
    ∃ D : Ring3, ∀ x, f x = eval x A * eval x D := by
  obtain ⟨B,hb,he⟩ := hf.represent
  have hd : A ∣ B := by
    by_contra hn
    exact hc.not_ge (bezout hg hs ha hb hp hn hu (fun i hi => (he _).trans (hz i hi)))
  obtain ⟨D,hd⟩ := hd
  exact ⟨D,fun x => by rw [← he,hd,map_mul]⟩

end Plane
end Directions.Anti

