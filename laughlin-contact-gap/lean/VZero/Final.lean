/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import VZero.Main
import VZero.Degrees1
import VZero.Degrees2
import VZero.Degrees3
import VZero.Degrees4
import VZero.Degrees5
import VZero.Degrees6
import VZero.Degrees7
import VZero.Degrees8
import VZero.Degrees9

/-! Written by a program: the finite list of matrices put together; **the theorem**. -/

namespace VZero
open Finset Cert
open scoped InnerProductSpace

theorem Tg_all : FourBody := fun {_N i j k l} h Φ hs M hM h1 n => by
  by_cases hn : Nt ≤ n
  · exact Tg_tail okPd okE thn i j Φ k l hn
  · have hn' : n < 48 := not_le.1 hn
    interval_cases n
    · exact Tg_small okPd ok0 okV0 (Or.inl rfl) h hs hM h1
    · exact Tg_small okPd ok1 okV1 (Or.inr (by norm_num)) h hs hM h1
    · exact Tg_small okPd ok2 okV2 (Or.inr (by norm_num)) h hs hM h1
    · exact Tg_small okPd ok3 okV3 (Or.inr (by norm_num)) h hs hM h1
    · exact Tg_small okPd ok4 okV4 (Or.inr (by norm_num)) h hs hM h1
    · exact Tg_small okPd ok5 okV5 (Or.inr (by norm_num)) h hs hM h1
    · exact Tg_small okPd ok6 okV6 (Or.inr (by norm_num)) h hs hM h1
    · exact Tg_small okPd ok7 okV7 (Or.inr (by norm_num)) h hs hM h1
    · exact Tg_small okPd ok8 okV8 (Or.inr (by norm_num)) h hs hM h1
    · exact Tg_small okPd ok9 okV9 (Or.inr (by norm_num)) h hs hM h1
    · exact Tg_small okPd ok10 okV10 (Or.inr (by norm_num)) h hs hM h1
    · exact Tg_small okPd ok11 okV11 (Or.inr (by norm_num)) h hs hM h1
    · exact Tg_small okPd ok12 okV12 (Or.inr (by norm_num)) h hs hM h1
    · exact Tg_small okPd ok13 okV13 (Or.inr (by norm_num)) h hs hM h1
    · exact Tg_small okPd ok14 okV14 (Or.inr (by norm_num)) h hs hM h1
    · exact Tg_small okPd ok15 okV15 (Or.inr (by norm_num)) h hs hM h1
    · exact Tg_small okPd ok16 okV16 (Or.inr (by norm_num)) h hs hM h1
    · exact Tg_small okPd ok17 okV17 (Or.inr (by norm_num)) h hs hM h1
    · exact Tg_small okPd ok18 okV18 (Or.inr (by norm_num)) h hs hM h1
    · exact Tg_small okPd ok19 okV19 (Or.inr (by norm_num)) h hs hM h1
    · exact Tg_small okPd ok20 okV20 (Or.inr (by norm_num)) h hs hM h1
    · exact Tg_mid okPd ok21 (by norm_num) thn i j k l Φ
    · exact Tg_mid okPd ok22 (by norm_num) thn i j k l Φ
    · exact Tg_mid okPd ok23 (by norm_num) thn i j k l Φ
    · exact Tg_mid okPd ok24 (by norm_num) thn i j k l Φ
    · exact Tg_mid okPd ok25 (by norm_num) thn i j k l Φ
    · exact Tg_mid okPd ok26 (by norm_num) thn i j k l Φ
    · exact Tg_mid okPd ok27 (by norm_num) thn i j k l Φ
    · exact Tg_mid okPd ok28 (by norm_num) thn i j k l Φ
    · exact Tg_mid okPd ok29 (by norm_num) thn i j k l Φ
    · exact Tg_mid okPd ok30 (by norm_num) thn i j k l Φ
    · exact Tg_mid okPd ok31 (by norm_num) thn i j k l Φ
    · exact Tg_mid okPd ok32 (by norm_num) thn i j k l Φ
    · exact Tg_mid okPd ok33 (by norm_num) thn i j k l Φ
    · exact Tg_mid okPd ok34 (by norm_num) thn i j k l Φ
    · exact Tg_mid okPd ok35 (by norm_num) thn i j k l Φ
    · exact Tg_mid okPd ok36 (by norm_num) thn i j k l Φ
    · exact Tg_mid okPd ok37 (by norm_num) thn i j k l Φ
    · exact Tg_mid okPd ok38 (by norm_num) thn i j k l Φ
    · exact Tg_mid okPd ok39 (by norm_num) thn i j k l Φ
    · exact Tg_mid okPd ok40 (by norm_num) thn i j k l Φ
    · exact Tg_mid okPd ok41 (by norm_num) thn i j k l Φ
    · exact Tg_mid okPd ok42 (by norm_num) thn i j k l Φ
    · exact Tg_mid okPd ok43 (by norm_num) thn i j k l Φ
    · exact Tg_mid okPd ok44 (by norm_num) thn i j k l Φ
    · exact Tg_mid okPd ok45 (by norm_num) thn i j k l Φ
    · exact Tg_mid okPd ok46 (by norm_num) thn i j k l Φ
    · exact Tg_mid okPd ok47 (by norm_num) thn i j k l Φ

/-- **The gap.**  For every number `N` of particles and every symmetric polynomial `ψ`: `|H ψ|² ≥ (1/3) <ψ, H ψ>`. -/
theorem gap_third : Gap (1/3) := gap_of_fourBody Tg_all
/-- No eigenvalue in `(0, 1/3)`, for every `N`. -/
theorem no_eigenvalue {N : ℕ} {ψ : Fock (Fin N)} (hψ : Boson ψ) (h0 : ψ ≠ 0) {E : ℝ} (hE : Ham N ψ = (E : ℂ) • ψ) : E = 0 ∨ 1/3 ≤ E :=
  gap_third.eigenvalue hψ h0 hE
end VZero
