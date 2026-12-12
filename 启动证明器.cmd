@echo off
setlocal
pushd "%~dp0" || exit /b 1
set "PYTHONDONTWRITEBYTECODE=1"
set "PYTHONUTF8=1"
if exist "runtime\python\python.exe" (
  "runtime\python\python.exe" -E -s -B -X utf8 gui.py
) else (
  python -B -X utf8 gui.py
)
if errorlevel 1 pause
popd
endlocal
