module

public import Lift30.Background.Orders.Corona28Rational
public import Directions.Arithmetic.Corona28Rigid

/-!
# Few rational-angle cosets force concyclicity

The number of directions is unrestricted. If all the directions belong
to k rotations of regular direction sets, the whole point set lies on a
Euclidean circle, possibly together with its centre, as soon as n>C k³.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise

namespace Directions.Corona

open Sight

variable {P A Q : Finset ℂ} {n m k h v r o : ℕ} {a b p u w z : ℂ} {F : PlaneMap}

/-- Number of cosets of the h-th roots needed to cover the direction codes. -/
def bands (P : Finset ℂ) (h : ℕ) := ((codes P).image (·^h)).card

/-- The number of ordered edges whose direction lies in this particular coset. -/
def load (P : Finset ℂ) (h : ℕ) (z : ℂ) :=
  ∑ y∈P, ((P.erase y).filter fun x => code (x-y)^h=z).card

theorem load_total (P : Finset ℂ) (h : ℕ) :
    ∑ z∈(codes P).image (·^h), load P h z = P.card*(P.card-1) := by
  unfold load
  rw [sum_comm]
  apply sum_const_nat
  intro y hy
  have ht : Set.MapsTo (fun x => code (x-y)^h) ↑(P.erase y) ↑((codes P).image (·^h)) :=
    fun _ hx => mem_image_of_mem _ (code_sub_mem (mem_erase.mp hx).2 hy (mem_erase.mp hx).1)
  rw [←card_eq_sum_card_fiberwise ht,card_erase_of_mem hy]

theorem load_best (hn : 2 ≤ P.card) (h : ℕ) :
    ∃ d ∈ codes P, P.card*(P.card-1) ≤ bands P h * load P h (d^h) := by
  have hD : ((codes P).image (·^h)).Nonempty :=
    (card_pos.mp (by rw [←card_lines];exact Jet.enough_directions hn)).image _
  obtain ⟨z,hz,ht⟩ := ((codes P).image (·^h)).exists_max_image (load P h) hD
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hz
  refine ⟨d,hd,?_⟩
  rw [←load_total P h,bands,←smul_eq_mul,←sum_const]
  exact sum_le_sum ht

theorem sim_bands (hu : u≠0) (hf : ∀ x, F x=w+u*x) (P : Finset ℂ) (h : ℕ) :
    bands (P.image F) h = bands P h := by
  have he : (codes (P.image F)).image (·^h) =
      ((codes P).image (·^h)).image ((code u)^h * ·) := by
    rw [codes_affine,codes,image_image,image_image,image_image]
    refine image_congr fun x _ => ?_
    simp only [Function.comp_apply,hf,add_sub_add_left_eq_sub,←mul_sub,code_mul,mul_pow]
  rw [bands,he,card_image_of_injective _ (mul_right_injective₀
    (pow_ne_zero _ (unit_ne (code_norm hu))))]
  rfl

theorem load_rotate (hd : z∈codes P) (hh : 0<h) :
    ∃ (u : ℂ) (hu : u≠0), load P h (z^h) ≤ edges (P.image (multiplyBy u hu)) h := by
  have hz := codes_unit hd
  obtain ⟨u,hu⟩ := Phase.root_exists (by decide : 0<2) (inv_ne_zero (unit_ne hz))
  have hu' : ‖u‖=1 := (pow_left_inj₀ (norm_nonneg u) zero_le_one (by decide : 2≠0)).mp
    (by rw [←norm_pow,hu,norm_inv,hz,inv_one,one_pow])
  let L := multiplyBy u (unit_ne hu')
  refine ⟨u,unit_ne hu',?_⟩
  rw [edges,sum_image L.injective.injOn,load]
  apply sum_le_sum
  intro y hy
  rw [←card_image_of_injective _ L.injective]
  apply card_le_card
  refine image_subset_iff.mpr fun x hx => ?_
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  refine Sight.member.mpr ⟨mem_image_of_mem L (mem_erase.mp hx).2,?_⟩
  change code (u*x-u*y) ∈ roots h
  rw [mem_roots hh,←mul_sub,code_mul,code_unit hu',hu,mul_pow,he,inv_pow,
    inv_mul_cancel₀ (pow_ne_zero _ (unit_ne hz))]

/-- One ordinary point off the circle and away from its centre can see at
most 18 vertices in each direction coset. -/
theorem fan_limit (hg : General P) (hh : 0<h) (hs : A⊆P) (ha : A ⊆ roots h)
    (hp : p∈P) (hne : p≠0) (ho : ‖p‖≠1) :
    A.card ≤ bands P h * 18 := by
  have hx : p∉A := fun x => ho (roots_unit hh (ha x))
  let S := A.image (fan p)
  have hS : S ⊆ codes P := by
    apply image_subset_iff.mpr
    exact fun x hx' => code_sub_mem (hs hx') hp (fun e => hx (e ▸ hx'))
  have ht : Set.MapsTo (fun x : ℂ => x^h) (S : Set ℂ) (((codes P).image (·^h)) : Set ℂ) :=
    fun x hx' => mem_image_of_mem (fun z : ℂ => z^h) (hS hx')
  have hc : S.card = A.card := card_image_of_injOn (hg.fan_injective hp hs hx)
  rw [←hc,card_eq_sum_card_fiberwise ht,bands,←smul_eq_mul,←sum_const]
  refine sum_le_sum fun d hd => ?_
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hd
  have hl : Duo.Arc (layer h w) h := ⟨hh,w,codes_unit hw,Subset.rfl⟩
  apply le_trans _ ((Ray.arc ha hh).old hl hne ho)
  apply card_le_card
  intro x hx'
  obtain ⟨hx',he⟩ := mem_filter.mp hx'
  exact mem_inter.mpr ⟨hx',(mem_layer hh (unit_ne (codes_unit hw))).mpr he⟩

theorem thin_bands (hg : General P) (hh : 0<h) (hf : ¬Round P) :
    Sight.thin P h (bands P h * 18) := by
  intro A ha u v hu hv
  obtain ⟨G,hG⟩ := Sight.plane (v:=v) hu
  have he : A.image G ⊆ roots h := image_subset_iff.mpr fun x hx => by rw [hG];exact hv x hx
  have hd : ¬DiscType (P.image G) := fun hd =>
    hf ⟨u,v,hu,fun x hx => by rw [←hG];exact hd _ (mem_image_of_mem _ hx)⟩
  unfold DiscType at hd
  push Not at hd
  obtain ⟨p,hp,h0,ho⟩ := hd
  have hb := fan_limit (hg.image_affine G) hh (image_mono G ha) he hp h0 ho
  rwa [card_image_of_injective _ G.injective,sim_bands hu hG] at hb

theorem Round.unrotate (hu : u≠0) (hc : Round (P.image (multiplyBy u hu))) : Round P := by
  obtain ⟨a,b,ha,hb⟩ := hc
  refine ⟨a*u,b,mul_ne_zero ha hu,fun x hx => ?_⟩
  rw [mul_assoc]
  exact hb _ (mem_image_of_mem _ hx)

theorem band_gain (hn : 2 ≤ n) (he : n*(n-1) ≤ k*m) : n^2 ≤ 2*k*m := by
  rw [sq,mul_assoc]
  exact le_trans (by rw [mul_left_comm]; exact Nat.mul_le_mul_left n (by omega) :
    n*n ≤ 2*(n*(n-1))) (Nat.mul_le_mul_left 2 he)

theorem band_error (hk : (2*k)^3 * Sight.constant < n) : (k*18)^2 ≤ 81*n := by
  have hp : 1≤Sight.constant := by unfold Sight.constant;omega
  have ht : k^2 ≤ k^3 := by
    by_cases hz : k=0
    · simp [hz]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  have hq := (Nat.mul_le_mul_left ((2*k)^3) hp).trans hk.le
  rw [mul_one,mul_pow] at hq
  rw [mul_pow]
  omega

/-- Even with no bound on the number of directions, finitely many rational
angular classes imply a circle with at most its centre added. -/
theorem bands_round (hg : General P) (hn : 2000 ≤ P.card) (hh : 0<h)
    (hk : (2*bands P h)^3*Sight.constant < P.card) : Round P := by
  obtain ⟨z,hz,he⟩ := load_best (by omega : 2 ≤ P.card) h
  obtain ⟨u,hu,he'⟩ := load_rotate hz hh
  let F := multiplyBy u hu
  have hc : (P.image F).card = P.card := card_image_of_injective _ F.injective
  have hb : bands (P.image F) h = bands P h :=
    sim_bands (u:=u) (w:=0) hu (by intro x;rw [zero_add];rfl) P h
  have hr := Sight.positive_density (by omega : 0<P.card) hk
    (band_gain (by omega) (he.trans (Nat.mul_le_mul_left _ he')))
  by_contra hf
  have ht := thin_bands (hg.image_affine F) hh (fun h' => hf (Round.unrotate hu h'))
  have hv := Sight.graph (hg.image_affine F) hh ht
  rw [hc,hb] at hv
  apply hr.not_ge
  apply Sight.combine hv
  apply Sight.error hn
  exact band_error hk

end Directions.Corona

