module

public import Lift30.Incidence.TangentEstimate

/-! # Uniform quadratic witnesses by a maximal Vandermonde triple

Choose three labels whose real times maximize the absolute Vandermonde
determinant. Every cardinal interpolation polynomial is bounded by one
on the whole labelled set. Thus the interpolant is within a factor four
of the smallest possible maximum error. No minimizer theorem is used.
-/

@[expose] public section

noncomputable section
namespace Lift30

def ClockQuadratic (P : ℝ → ℝ) : Prop := ∃ a b c : ℝ, ∀ x, P x = a+b*x+c*x^2

def clockVandermonde (a b c : ℝ) : ℝ := (a-b)*(a-c)*(b-c)

def clockInterpolate (a b c u v w x : ℝ) : ℝ :=
  (clockVandermonde x b c*u + clockVandermonde a x c*v + clockVandermonde a b x*w) /
    clockVandermonde a b c

theorem ClockQuadratic.adjust {P Q : ℝ → ℝ} (hP : ClockQuadratic P)
    (hQ : ClockQuadratic Q) (E T : ℝ) :
    ClockQuadratic (fun x => P x + E*Q (x/T)) := by
  obtain ⟨a,b,c,hp⟩ := hP
  obtain ⟨r,s,t,hq⟩ := hQ
  refine ⟨a+E*r,b+E*s/T,c+E*t/T^2,?_⟩
  intro x
  simp only [hp,hq]
  ring

theorem clockInterpolate_quadratic (a b c u v w : ℝ) :
    ClockQuadratic (clockInterpolate a b c u v w) := by
  let P := clockInterpolate a b c u v w
  refine ⟨P 0,(P 1-P (-1))/2,(P 1+P (-1))/2-P 0,?_⟩
  intro x
  unfold P clockInterpolate clockVandermonde
  ring

theorem clockInterpolate_exact {a b c : ℝ} (hne : clockVandermonde a b c ≠ 0)
    {Q : ℝ → ℝ} (hQ : ClockQuadratic Q) (x : ℝ) :
    clockInterpolate a b c (Q a) (Q b) (Q c) x = Q x := by
  obtain ⟨r,s,t,hq⟩ := hQ
  apply (div_eq_iff hne).mpr
  rw [hq,hq,hq,hq]
  unfold clockVandermonde
  ring

theorem clockInterpolate_bound {a b c u v w x H : ℝ}
    (hne : clockVandermonde a b c ≠ 0)
    (h₁ : |clockVandermonde x b c| ≤ |clockVandermonde a b c|)
    (h₂ : |clockVandermonde a x c| ≤ |clockVandermonde a b c|)
    (h₃ : |clockVandermonde a b x| ≤ |clockVandermonde a b c|)
    (hu : |u| ≤ H) (hv : |v| ≤ H) (hw : |w| ≤ H) :
    |clockInterpolate a b c u v w x| ≤ 3*H := by
  unfold clockInterpolate
  rw [abs_div]
  apply (div_le_iff₀ (abs_pos.mpr hne)).mpr
  apply (abs_add_three _ _ _).trans
  rw [abs_mul,abs_mul,abs_mul]
  have hu' := mul_le_mul h₁ hu (abs_nonneg _) (abs_nonneg _)
  have hv' := mul_le_mul h₂ hv (abs_nonneg _) (abs_nonneg _)
  have hw' := mul_le_mul h₃ hw (abs_nonneg _) (abs_nonneg _)
  linarith only [hu',hv',hw']

theorem clockInterpolate_sub {a b c : ℝ} (hne : clockVandermonde a b c ≠ 0)
    {Q : ℝ → ℝ} (hQ : ClockQuadratic Q) (u v w x : ℝ) :
    clockInterpolate a b c u v w x - Q x =
      clockInterpolate a b c (u-Q a) (v-Q b) (w-Q c) x := by
  rw [← clockInterpolate_exact hne hQ x]
  unfold clockInterpolate
  ring

variable {J : Type*} {τ d : J → ℝ} {S : Set J}

/-- The chosen time labels may be different even at identical times.
This condition requires some triple at distinct times. -/
def ThreeTimes (τ : J → ℝ) (S : Set J) : Prop :=
  ∃ i ∈ S, ∃ j ∈ S, ∃ k ∈ S, clockVandermonde (τ i) (τ j) (τ k) ≠ 0

def Nonquadratic (τ d : J → ℝ) (S : Set J) : Prop :=
  ¬∃ Q : ℝ → ℝ, ClockQuadratic Q ∧ ∀ i ∈ S, d i = Q (τ i)

theorem ThreeTimes.of_ne {i j k : J} (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S)
    (hij : τ i ≠ τ j) (hik : τ i ≠ τ k) (hjk : τ j ≠ τ k) : ThreeTimes τ S :=
  ⟨i,hi,j,hj,k,hk,mul_ne_zero
    (mul_ne_zero (sub_ne_zero.mpr hij) (sub_ne_zero.mpr hik)) (sub_ne_zero.mpr hjk)⟩

private theorem finite_argmax (f : J → ℝ) (hs : S.Finite) (hne : S.Nonempty) :
    ∃ i ∈ S, ∀ j ∈ S, f j ≤ f i := by
  classical
  have he : hs.toFinset.Nonempty := by simpa using hne
  obtain ⟨i,hi,h⟩ := hs.toFinset.exists_max_image f he
  exact ⟨i,hs.mem_toFinset.mp hi,fun j hj => h j (hs.mem_toFinset.mpr hj)⟩

theorem ThreeTimes.maximal (hs : S.Finite) (ht : ThreeTimes τ S) :
    ∃ i ∈ S, ∃ j ∈ S, ∃ k ∈ S,
      clockVandermonde (τ i) (τ j) (τ k) ≠ 0 ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
        |clockVandermonde (τ a) (τ b) (τ c)| ≤ |clockVandermonde (τ i) (τ j) (τ k)| := by
  obtain ⟨a,ha,b,hb,c,hc,hne⟩ := ht
  let f : J × J × J → ℝ := fun r => |clockVandermonde (τ r.1) (τ r.2.1) (τ r.2.2)|
  have h₀ : (a,b,c) ∈ S ×ˢ S ×ˢ S := ⟨ha,hb,hc⟩
  obtain ⟨⟨i,j,k⟩,⟨hi,hj,hk⟩,hm⟩ :=
    finite_argmax f (hs.prod (hs.prod hs)) ⟨_,h₀⟩
  exact ⟨i,hi,j,hj,k,hk,abs_pos.mp ((abs_pos.mpr hne).trans_le (hm _ h₀)),
    fun x hx y hy z hz => hm (x,y,z) ⟨hx,hy,hz⟩⟩

/-- Uniform witnesses of nonquadraticity after subtracting P. -/
structure QuadraticFit (τ d : J → ℝ) (S : Set J) (P : ℝ → ℝ) (E : ℝ) : Prop where
  polynomial : ClockQuadratic P
  positive : 0 < E
  error : ∀ i ∈ S, |d i-P (τ i)| ≤ E
  witness : ∀ Q, ClockQuadratic Q → ∃ i ∈ S, E/4 ≤ |d i-Q (τ i)|

theorem quadratic_fit_exists (hs : S.Finite) (ht : ThreeTimes τ S)
    (hn : Nonquadratic τ d S) :
    ∃ P E, QuadraticFit τ d S P E := by
  obtain ⟨i,hi,j,hj,k,hk,hne,hm⟩ := ht.maximal hs
  let P := clockInterpolate (τ i) (τ j) (τ k) (d i) (d j) (d k)
  have hp : ClockQuadratic P := clockInterpolate_quadratic _ _ _ _ _ _
  obtain ⟨r,hr,hmax⟩ := finite_argmax (fun l => |d l-P (τ l)|) hs ⟨i,hi⟩
  let E := |d r-P (τ r)|
  refine ⟨P,E,hp,?_,hmax,?_⟩
  · by_contra! hneg
    exact hn ⟨P,hp,fun l hl => sub_eq_zero.mp
      (abs_nonpos_iff.mp ((hmax l hl).trans hneg))⟩
  intro Q hQ
  obtain ⟨s,hs',hbound⟩ := finite_argmax (fun l => |d l-Q (τ l)|) hs ⟨i,hi⟩
  have herr : |P (τ r)-Q (τ r)| ≤ 3*|d s-Q (τ s)| := by
    unfold P
    rw [clockInterpolate_sub hne hQ]
    exact clockInterpolate_bound hne (hm r hr j hj k hk) (hm i hi r hr k hk)
      (hm i hi j hj r hr) (hbound i hi) (hbound j hj) (hbound k hk)
  refine ⟨s,hs',?_⟩
  have htri := abs_sub_le (d r) (Q (τ r)) (P (τ r))
  rw [abs_sub_comm (Q (τ r)) (P (τ r))] at htri
  unfold E
  linarith only [htri,herr,hbound r hr]

/-- A fixed finite obstruction survives in every sufficiently large window. -/
theorem Nonquadratic.eventual (hn : Nonquadratic τ d S) (ht : ThreeTimes τ S) :
    ∃ R₀ : ℝ, ∀ R ≥ R₀,
      ThreeTimes τ (labelWindow τ S R) ∧ Nonquadratic τ d (labelWindow τ S R) := by
  obtain ⟨i,hi,j,hj,k,hk,hne⟩ := ht
  let P := clockInterpolate (τ i) (τ j) (τ k) (d i) (d j) (d k)
  have hp : ClockQuadratic P := clockInterpolate_quadratic _ _ _ _ _ _
  have bad : ∃ l ∈ S, d l ≠ P (τ l) := by
    by_contra! h
    exact hn ⟨P,hp,h⟩
  obtain ⟨l,hl,hbad⟩ := bad
  refine ⟨max (max |τ i| |τ j|) (max |τ k| |τ l|),?_⟩
  intro R hR
  obtain ⟨h₀,h₁⟩ := max_le_iff.mp hR
  have hi' : i ∈ labelWindow τ S R := ⟨hi,(max_le_iff.mp h₀).1⟩
  have hj' : j ∈ labelWindow τ S R := ⟨hj,(max_le_iff.mp h₀).2⟩
  have hk' : k ∈ labelWindow τ S R := ⟨hk,(max_le_iff.mp h₁).1⟩
  have hl' : l ∈ labelWindow τ S R := ⟨hl,(max_le_iff.mp h₁).2⟩
  refine ⟨⟨i,hi',j,hj',k,hk',hne⟩,?_⟩
  rintro ⟨Q,hQ,he⟩
  apply hbad
  unfold P
  rw [he l hl',he i hi',he j hj',he k hk',clockInterpolate_exact hne hQ]

end Lift30
