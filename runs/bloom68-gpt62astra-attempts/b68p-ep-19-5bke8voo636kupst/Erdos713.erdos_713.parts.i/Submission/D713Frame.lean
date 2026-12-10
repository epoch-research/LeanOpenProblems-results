import Submission.D713FrameTrim
import Submission.D713FrameBridge

/-! # Square-free split-diagonal rigidity

At the square threshold the frame-count lower bound is asymptotically the
capacity of all the pencil tables. A single padded table therefore has
near-maximal ordered intercalates, giving binary order for its side length. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace D713.Frame
open SimpleGraph Finset BookBounds Filter Latin
open scoped Classical Topology
noncomputable section

private theorem ord_pos {n : ℕ} (hn : 0 < n) : 0 < order n :=
  Nat.cast_pos.mp ((radius_pos hn).trans_le (radius_le_order n))

private theorem normalized {n D B I : ℕ} (hn : 0 < n) (hD : 0 < D)
    (count : n^4 ≤ 24*(B*n^2 + n^2*D^3 + 3*B*D^4) + n*D^3*I) :
    let r := BookBounds.radius n; let R := (D:ℝ)/r; let b := (B:ℝ)/(n:ℝ)^2
    (1-24*(b + R^3/r + 3*b*R^4))/R^6 ≤ (I:ℝ)/(D:ℝ)^3 := by
  dsimp only
  have hr := radius_pos hn
  have hd : (0:ℝ) < D := by positivity
  have hp : (0:ℝ) < n := by positivity
  have h : (1:ℝ) ≤ (24*(B*(n:ℝ)^2 + (n:ℝ)^2*(D:ℝ)^3 + 3*B*(D:ℝ)^4) + n*(D:ℝ)^3*I)/(n:ℝ)^4 :=
    (one_le_div (by positivity)).mpr (by exact_mod_cast count)
  apply (div_le_iff₀ (by positivity)).mpr
  have eq : (24*(B*(n:ℝ)^2 + (n:ℝ)^2*(D:ℝ)^3 + 3*B*(D:ℝ)^4) + n*(D:ℝ)^3*I)/(n:ℝ)^4 =
      24*((B:ℝ)/(n:ℝ)^2 + ((D:ℝ)/BookBounds.radius n)^3/BookBounds.radius n +
        3*((B:ℝ)/(n:ℝ)^2)*((D:ℝ)/BookBounds.radius n)^4) + ((I:ℝ)/(D:ℝ)^3)*((D:ℝ)/BookBounds.radius n)^6 := by
    rw [← radius_sq n]; field_simp
  rw [eq] at h; linarith only [h]

theorem abundant_tables {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) (H : (i : ℕ) → SimpleGraph (Fin (n i)))
    (sf : ∀ i, SquareFree (H i)) (free : ∀ i, Split.Free (H i)) (cap : ∀ i x, (nbr (H i) x).card ≤ order (n i))
    (hb : Tendsto (fun i ↦ ((bad (H i)).card:ℝ)/(n i:ℝ)^2) atTop (𝓝 0)) :
    ∃ T : (i : ℕ) → Fin (order (n i)) → Fin (order (n i)) → Fin (order (n i)) → Prop,
      (∀ i, PartialLatin (T i)) ∧ Tendsto (fun i ↦ ((intercalates (T i)).card:ℝ)/(order (n i):ℝ)^3) atTop (𝓝 1) := by
  let D i := order (n i)
  let B i := (bad (H i)).card
  have chooseT (i) : ∃ T : Fin (D i) → Fin (D i) → Fin (D i) → Prop, PartialLatin T ∧
      (0 < n i → (n i)^4 ≤ 24*(B i*(n i)^2 + (n i)^2*(D i)^3 + 3*B i*(D i)^4) + n i*(D i)^3*(intercalates T).card) := by
    by_cases hi : 0 < n i
    · let : Nonempty (Fin (n i)) := ⟨⟨0,hi⟩⟩
      let : Nonempty (Fin (D i)) := ⟨⟨0,ord_pos hi⟩⟩
      let M : Lists (H i) (D i) := lists (cap i)
      obtain ⟨t,ht⟩ := frame_bound M (sf i) (free i)
      exact ⟨table M t,table_latin M (sf i) t,fun _ ↦ by simpa only [Fintype.card_fin] using ht⟩
    · exact ⟨fun _ _ _ ↦ False,⟨fun h ↦ h.elim,fun h ↦ h.elim,fun h ↦ h.elim⟩,fun h ↦ (hi h).elim⟩
  choose T hL bound using chooseT
  have hR := order_ratio.comp hn
  have hr := radius_top.comp hn
  have he := ((hb.add ((hR.pow 3).div_atTop hr)).add ((hb.const_mul 3).mul (hR.pow 4))).const_mul 24
  have lo := (he.const_sub 1).div (hR.pow 6) (by norm_num)
  norm_num at lo
  have pos := hn.eventually (eventually_gt_atTop 0)
  refine ⟨T,hL,tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds ?_ ?_⟩
  · filter_upwards [pos] with i hi using normalized hi (ord_pos hi) (bound i hi)
  · filter_upwards [pos] with i hi
    apply (div_le_one (pow_pos (Nat.cast_pos.mpr (ord_pos hi)) 3)).mpr
    exact_mod_cast (show (intercalates (T i)).card ≤ (D i)^3 by
      have := card_le_univ (intercalates (T i)); simpa [sq,pow_succ,mul_assoc] using this)

end
end D713.Frame

namespace D713
open SimpleGraph Filter BookBounds D713.Frame
open scoped Classical Topology

theorem rigidSplit : RigidSplit := by
  intro n hn Q sf free hs
  obtain ⟨H,leH,cap,hb⟩ := regularize hn Q sf hs
  have sfH (i) : SquareFree (H i) := fun _ _ _ _ ne a b c d ↦ sf i ne (leH i a) (leH i b) (leH i c) (leH i d)
  have hfH (i) : Split.Free (H i) := fun h ↦ free i (h.trans (IsContained.of_le (leH i)))
  obtain ⟨T,L,hT⟩ := abundant_tables hn H sfH hfH cap hb
  obtain ⟨j,hj⟩ := Latin.near_maximal_intercalates (order_top.comp hn) T L hT
  have lim := ((hj.div (order_ratio.comp hn) (by norm_num)).pow 2)
  norm_num at lim
  refine ⟨j,lim.congr' ?_⟩
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
  have hr := radius_pos hi
  have hd : (0:ℝ) < order (n i) := hr.trans_le (radius_le_order _)
  have h4 : (4:ℝ)^(j i) = ((2:ℝ)^(j i))^2 := by rw [← pow_mul,Nat.mul_comm,pow_mul]; norm_num
  change (((order (n i):ℝ)/(2:ℝ)^j i)/((order (n i):ℝ)/BookBounds.radius (n i)))^2 = (n i:ℝ)/(4:ℝ)^j i
  rw [h4]; field_simp; rw [radius_sq]

end D713
