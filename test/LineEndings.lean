import Rbs.LineEndings

open Rbs.LineEndings

private def offsets := chunks "🍵\r\nmap\r #$ String".toList

example : cooked offsets = "🍵\nmap\r #$ String".toList := by decide
example : raw offsets = "🍵\r\nmap\r #$ String".toList := by decide
example : rawByteOffset offsets 7 = 11 := by decide
example : lift offsets 7 9 = some (8, 9) := by decide
example : lift offsets 7 10 = none := by decide
example : lift offsets 0 2 = some (0, 3) := by decide
