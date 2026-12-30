module

public import Addenda.Asymptotics.Steps28NormCode

/-!
# Reduction of real ratios to bounded-degree norm data

A projected multiplier may vanish, even when the original value is nonzero.
In that case its coefficient vector belongs to a proper subspace. If it survives,
one norm code bounds the projected ratios. Inside a fiber, the pairwise cross
products of the original numerators and denominators lie in a proper subspace.
Only the second descent contributes a power of the size parameter.
-/

@[expose] public section
noncomputable section

open Finset Module

namespace Directions.BandGap.Escape28.Clock.Steps

variable {ι E : Type} [Fintype ι] {k d p R : ℕ} {S : Subalgebra ℚ ℝ}
    {w : ι → ℝ} {x : ℝ} {m : ι → ℤ}

def Tested (k d : ℕ) (w : ι → ℝ) (R : ℕ) (x : ℝ) (m : ι → ℤ) : Prop :=
  word w m ≠ 0 ∧ Small m R ∧ ∀ j : Fin (k+1),
    InBox w R (word w m * ((j.val:ℝ)-x)^d)

variable [Field E] [Algebra ℚ E] {f : S →ₐ[ℚ] E} {z : ι → E}
def Respects (w : ι → ℝ) (f : S →ₐ[ℚ] E) (z : ι → E) :=
  ∀ (a b : S) (v u : ι → ℤ), (a:ℝ)*word w v = (b:ℝ)*word w u →
    f a * word z v = f b * word z u

theorem Tested.pass {a b : S} (h : Tested k d w R x m) (hf : Respects w f z)
    (ha : (a:ℝ) = x*(b:ℝ)) (hb : f b ≠ 0) (hm : word z m ≠ 0) :
    Powered k d z R (f a / f b) := by
  refine ⟨word z m,hm,⟨m,h.2.1,rfl⟩,fun j => ?_⟩
  obtain ⟨v,hv,he⟩ := h.2.2 j
  have eq : (f b)^d * word z v = ((j.val:E)*f b-f a)^d * word z m := by
    have e := hf (b^d) (((j.val:S)*b-a)^d) v m (by
      push_cast
      rw [ha,he,← sub_mul,mul_pow]
      ring)
    simpa only [map_pow,map_sub,map_mul,map_natCast] using e
  refine ⟨v,hv,?_⟩
  rw [sub_div' hb,div_pow,← mul_div_assoc]
  apply (eq_div_iff (pow_ne_zero d hb)).mpr
  rw [mul_comm,eq,mul_comm]

def Count (k d p : ℕ) (w : ι → ℝ) (U : Submodule ℚ S)
    (V : Submodule ℚ (ι → ℚ)) : Prop :=
  ∃ C : ℕ, ∀ N : ℕ, 0 < N → ∀ (T : Finset ℝ) (a b : ℝ → S) (m : ℝ → ι → ℤ),
    (∀ x ∈ T, (a x:ℝ) = x*(b x:ℝ) ∧ (b x:ℝ) ≠ 0) →
    (∀ x ∈ T, ∀ y ∈ T, a x*b y-a y*b x ∈ U) →
    (∀ x ∈ T, coeff (m x) ∈ V) →
    (∀ x ∈ T, Tested k d w (N^p) x (m x)) →
      T.card ≤ C * N^(2*(k+1)*finrank ℚ U)

theorem count_bot (k d p : ℕ) (w : ι → ℝ) (V : Submodule ℚ (ι → ℚ)) :
    Count k d p w (S := S) ⊥ V := by
  refine ⟨1,fun N hn T a b m hab hU _ _ => ?_⟩
  rw [finrank_bot,mul_zero,pow_zero,mul_one]
  apply card_le_one.mpr
  intro x hx y hy
  have h : a x*b y - a y*b x = 0 := hU x hx y hy
  have he := congrArg (fun t : S => (t:ℝ)) h
  change (a x:ℝ)*b y-(a y:ℝ)*b x = 0 at he
  rw [(hab x hx).1,(hab y hy).1,mul_assoc,mul_assoc,mul_comm (b y:ℝ),sub_eq_zero] at he
  exact mul_right_cancel₀ (mul_ne_zero (hab x hx).2 (hab y hy).2) he

theorem power_step {N i j a C L : ℕ} (hn : 0 < N) (hij : i < j) :
    C * N^(a*i) * (L*N^a) ≤ C*L * N^(a*j) := by
  rw [mul_mul_mul_comm C,← pow_add,← Nat.mul_succ]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn
    (Nat.mul_le_mul_left a hij))

theorem Count.lift [FiniteDimensional ℚ E]
    {U : Submodule ℚ S} [FiniteDimensional ℚ U] {V : Submodule ℚ (ι → ℚ)}
    (hd : 0 < d) (hp : p*k ≤ d) (hk : finrank ℚ E ≤ k)
    (hf : Respects w f z)
    (hr : U ⊓ LinearMap.ker f.toLinearMap < U)
    (h₁ : Count k d p w (U ⊓ LinearMap.ker f.toLinearMap) V)
    (h₂ : Count k d p w U (V ⊓ LinearMap.ker (ratWord z))) :
    Count k d p w U V := by
  classical
  obtain ⟨C,hC⟩ := h₁
  obtain ⟨D,hD⟩ := h₂
  obtain ⟨L,hL⟩ := powered_count hk hd hp z
  let U' := U ⊓ LinearMap.ker f.toLinearMap
  have hu : finrank ℚ U' < finrank ℚ U := Submodule.finrank_lt_finrank_of_lt hr
  refine ⟨D+(C+C*L),fun N hn T a b m hab hU hV h => ?_⟩
  let B := T.filter fun x => word z (m x) ≠ 0
  let A := T.filter fun x => word z (m x) = 0
  let Z := B.filter fun x => f (b x) = 0
  let G := B.filter fun x => f (b x) ≠ 0
  have ht : A.card + (Z.card + G.card) = T.card := by
    rw [show Z.card + G.card = B.card from card_filter_add_card_filter_not (fun x => f (b x) = 0)]
    exact card_filter_add_card_filter_not (fun x => word z (m x) = 0)
  have ha : A.card ≤ D * N^(2*(k+1)*finrank ℚ U) := by
    have hs : A ⊆ T := filter_subset ..
    refine hD N hn A a b m (fun x hx => hab _ (hs hx))
      (fun x hx y hy => hU _ (hs hx) _ (hs hy)) (fun x hx => ⟨hV _ (hs hx),?_⟩)
      (fun x hx => h _ (hs hx))
    change ratWord z (coeff (m x)) = 0
    rw [ratWord_coeff]
    exact (mem_filter.mp hx).2
  have hsub (Y : Finset ℝ) (hY : Y ⊆ T)
      (he : ∀ x ∈ Y, ∀ y ∈ Y, f (a x)*f (b y) = f (a y)*f (b x)) :
      Y.card ≤ C * N^(2*(k+1)*finrank ℚ U') := by
    refine hC N hn Y a b m (fun x hx => hab _ (hY hx))
      (fun x hx y hy => ⟨hU _ (hY hx) _ (hY hy),?_⟩) (fun x hx => hV _ (hY hx))
      (fun x hx => h _ (hY hx))
    change f _ = 0
    rw [map_sub,map_mul,map_mul,he _ hx _ hy,sub_self]
  have hZ : Z.card ≤ C * N^(2*(k+1)*finrank ℚ U) := by
    apply (hsub Z ((filter_subset ..).trans (filter_subset ..)) ?_).trans
    · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (Nat.mul_le_mul_left _ hu.le))
    intro x hx y hy
    rw [(mem_filter.mp hx).2,(mem_filter.mp hy).2,mul_zero,mul_zero]
  let g := fun x => f (a x) / f (b x)
  have hs : G ⊆ T := (filter_subset ..).trans (filter_subset ..)
  have hI : (G.image g).card ≤ L * N^(2*(k+1)) := by
    apply hL N hn
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact (h x (hs hx)).pass hf (hab x (hs hx)).1 (mem_filter.mp hx).2
      (mem_filter.mp (mem_filter.mp hx).1).2
  have hG : G.card ≤ C*L * N^(2*(k+1)*finrank ℚ U) := by
    have he (v) (_ : v ∈ G.image g) :
        (G.filter fun x => g x = v).card ≤ C * N^(2*(k+1)*finrank ℚ U') := by
      apply hsub _ ((filter_subset ..).trans hs)
      intro x hx y hy
      obtain ⟨hx,ex⟩ := mem_filter.mp hx
      obtain ⟨hy,ey⟩ := mem_filter.mp hy
      exact (div_eq_div_iff (mem_filter.mp hx).2 (mem_filter.mp hy).2).mp (ex.trans ey.symm)
    exact (card_le_mul_card_image_of_maps_to (f := g)
      (fun _ hx => mem_image_of_mem g hx) _ he).trans
        ((Nat.mul_le_mul_left _ hI).trans (power_step hn hu))
  rw [← ht,add_mul,add_mul]
  exact Nat.add_le_add ha (Nat.add_le_add hZ hG)

end Directions.BandGap.Escape28.Clock.Steps
