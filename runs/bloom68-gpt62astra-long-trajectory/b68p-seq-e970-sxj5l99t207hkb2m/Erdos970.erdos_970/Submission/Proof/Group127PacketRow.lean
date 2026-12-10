import Submission.Proof.Group127Slots

/-! # The Packet126 CRT rule on the honest stored digits

This identity is exact for any trial-blind public weight which vanishes
off the numerical mask. It uses the actual stored residue at every slot,
not a hypothesized common CRT digit. -/
namespace Erdos970.Research.Group127
open Finset Supply126 Surplus127 ClassSmooth126 Packet126
open scoped BigOperators Classical
noncomputable section
variable {F : Family} {g : Key F.r}

theorem packet_row {H p R J V : ℕ} (pos : ∀ i, 0<g.S i) (bound : ∀ i x, (population g pos).name i x < V) (hV : 0<V)
    (pr : p.Prime) (above : F.cap<p) (j : Fin J) (W : Fin J → ℕ → (Fin F.r → ℕ) → ℂ)
    (zero : ∀ q u, ¬mask F H g q u → W j q u=0) (q : ℕ) (y : (population g pos).Seed) :
    let u := namesAt g pos y; let n := ∏ i,u i; let w := glyph g.m R
    (population g pos).integrand bound (crtRule g.h W) g.m g.h j (residueDigits hV (fun s => w s p)) (fun s => w s p) q y =
      W j q u * phase n g.h (w n p) q * phase q g.h (w q p) n := by
  dsimp only
  let w := fun s => glyph g.m R s p
  let v := (population g pos).entries bound (residueDigits hV w) y
  let u := namesAt g pos y
  change masked (crtRule g.h W) g.m j q v * phase q g.h (w q) (product v) = W j q u * phase (product v) g.h (w (product v)) q * phase q g.h (w q) (product v)
  congr 1
  by_cases ok : mask F H g q u
  · obtain ⟨pq,pu,inj,qn,cq,_⟩ := eligible_data ok pr above
    have cop : CoprimeRow v := fun i l h => (Nat.coprime_primes (pu i) (pu l)).mpr (fun e => h (inj e))
    have dig (i) : ZMod.castHom (dvd_prod_of_mem (moduli v) (mem_univ i)) (ZMod (moduli v i)) (w (product v)) = ((v i).2.val : ZMod (moduli v i)) := by
      change ZMod.castHom _ _ ((R/(p*g.m):ℕ):ZMod (product v)) = _
      rw [map_natCast]; exact (residueDigits_spec hV w (pu i).ne_zero (bound i (y i))).symm
    have mb := pq.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_right (dvd_mul_left g.m p) cq.symm)
    have hu : (product v : ZMod q) ≠ 0 := fun he => pq.coprime_iff_not_dvd.mp qn ((ZMod.natCast_eq_zero_iff ..).mp he)
    exact masked_crtRule g.h W cop (w (product v)) dig mb pu hu
  · have bad := zero q u ok; change W j q (moduli v)=0 at bad
    change masked (crtRule g.h W) g.m j q v = W j q (moduli v)*_
    rw [bad,zero_mul]; unfold masked crtRule; split_ifs <;> simp [bad]

end
end Erdos970.Research.Group127
