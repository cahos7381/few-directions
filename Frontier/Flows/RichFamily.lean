/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.RichPencil

/-!
# A dense quotient graph for maps on a short dictionary
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Rich

variable {A X P Q U : Finset ℂ} {K n L M C B s b t u : ℕ} {d x y : ℂ}

open Motion Quotients

variable {G F : Finset Motion} {g h : Motion}

def domain (P U : Finset ℂ) (g : Motion) := U.filter fun z => g.act z ∈ P

def sources (P : Finset ℂ) (g : Motion) := P.filter fun z => g.act z ∈ P

def family (P : Finset ℂ) (G : Finset Motion) (C : ℕ) :=
  (G/G).filter fun g => P.card ≤ C*(sources P g).card

theorem family_bound (P : Finset ℂ) (G : Finset Motion)
    (hc : 0 < C) (hn : 6*C ≤ P.card) :
    (family P G C).card ≤ 290*C^3*P.card := by
  apply rich_card hc hn
  have he : (visits P (family P G C)).card = ∑ g ∈ family P G C, (sources P g).card := by
    simp only [visits,sources,Dilations.card_as_sum,sum_product]
  rw [he,mul_sum,mul_comm P.card,←smul_eq_mul,←sum_const]
  exact sum_le_sum (fun _ hg => (mem_filter.mp hg).2)

theorem overlap (P U : Finset ℂ) (g h : Motion) :
    (domain P U g ∩ domain P U h).card ≤ (sources P (g/h)).card := by
  apply card_le_card_of_injOn h.act
  · intro z hz
    obtain ⟨hz,hz'⟩ := mem_inter.mp hz
    exact mem_filter.mpr ⟨(mem_filter.mp hz').2,by
      rw [←act_mul,div_mul_cancel];exact (mem_filter.mp hz).2⟩
  exact h.injective.injOn

theorem second_count (P U : Finset ℂ) (G : Finset Motion) :
    (∑ g ∈ G, (domain P U g).card)^2 ≤ U.card *
      ∑ h ∈ G, ∑ g ∈ G, (domain P U g ∩ domain P U h).card := by
  let I := fun g z => if (g : Motion).act z ∈ P then (1 : ℕ) else 0
  have h₁ (g) : (domain P U g).card = ∑ z ∈ U, I g z := Dilations.card_as_sum ..
  have h₂ (g h) : (domain P U g ∩ domain P U h).card = ∑ z ∈ U, I h z * I g z := by
    have he : domain P U g ∩ domain P U h = U.filter (fun z => g.act z ∈ P ∧ h.act z ∈ P) := by
      ext z
      simp only [domain,mem_inter,mem_filter]
      tauto
    rw [he,Dilations.card_as_sum]
    apply sum_congr rfl
    intro z _
    unfold I
    split_ifs <;> simp_all only [and_false,false_and,mul_one,mul_zero]
    tauto
  simp only [h₁,h₂]
  have hs (h) : (∑ g ∈ G, ∑ z ∈ U, I h z * I g z) =
      ∑ z ∈ U, I h z * ∑ g ∈ G, I g z := by rw [sum_comm];simp only [mul_sum]
  simp only [hs]
  rw [sum_comm,sum_comm (f:=fun h z => I h z * ∑ g ∈ G, I g z)]
  simp only [←sum_mul,←sq]
  simpa only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one] using
    (sum_mul_sq_le_sq_mul_sq U (fun _ => 1) (fun z => ∑ g ∈ G, I g z))

theorem mass (hn : 0 < P.card) (hu : U.card ≤ L*P.card)
    (hd : ∀ g ∈ G, P.card ≤ K*(domain P U g).card) :
    G.card^2 ≤ 2*(K^2*L) * ∑ x ∈ G, (nbr G (family P G (2*(K^2*L))) x).card := by
  let c := K^2*L
  let S := family P G (2*c)
  have h : G.card*P.card ≤ K * ∑ g ∈ G, (domain P U g).card := by
    rw [mul_sum,←smul_eq_mul,←sum_const]
    exact sum_le_sum hd
  have hz := Nat.pow_le_pow_left h 2
  rw [mul_pow K] at hz
  have hh := hz.trans (Nat.mul_le_mul_left _ ((second_count P U G).trans (Nat.mul_le_mul_right _ hu)))
  let M := ∑ h ∈ G, ∑ g ∈ G, (domain P U g ∩ domain P U h).card
  have he : G.card^2*P.card ≤ c*M := by
    apply Nat.le_of_mul_le_mul_left _ hn
    unfold c M
    linarith only [hh]
  have hs (h) (hh' : h ∈ G) (g) (hg : g ∈ G) :
      2*c*(domain P U g ∩ domain P U h).card ≤
        P.card + 2*c*P.card*(if g/h ∈ S then 1 else 0) := by
    split
    · rw [mul_one]
      exact (Nat.mul_le_mul_left _ ((overlap ..).trans (card_filter_le ..))).trans
        (Nat.le_add_left ..)
    next hn' =>
      rw [mul_zero,add_zero]
      exact le_of_not_ge fun h' => hn' (mem_filter.mpr
        ⟨div_mem_div hg hh',h'.trans (Nat.mul_le_mul_left _ (overlap ..))⟩)
  have hv := sum_le_sum (fun h hh' => sum_le_sum (hs h hh'))
  simp only [←mul_sum,sum_add_distrib,sum_const,smul_eq_mul] at hv
  have ht : (∑ h ∈ G, ∑ g ∈ G, if g/h ∈ S then 1 else 0 : ℕ) =
      ∑ h ∈ G, (nbr G S h).card := by simp only [nbr,Dilations.card_as_sum]
  rw [ht] at hv
  apply Nat.le_of_mul_le_mul_left _ hn
  change P.card*G.card^2 ≤ P.card*(2*c*∑ h ∈ G, (nbr G S h).card)
  unfold M at he
  linarith only [hv,he]

end Directions.BandGap.Lift.Rich
