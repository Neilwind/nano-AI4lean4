@echo off
setlocal
pushd "%~dp0" || exit /b 1
if exist "app\portable.json" goto portable
set "PYTHONUTF8=1"
set "PYTHONDONTWRITEBYTECODE=1"
if exist "runtime\python\python.exe" goto private
python -B -X utf8 nano.py %*
goto done
:private
"runtime\python\python.exe" -E -s -B -X utf8 nano.py %*
goto done
:portable
if not exist "app\runtime\python\python.exe" goto missing
"app\runtime\python\python.exe" -E -s -B -X utf8 app\nano.py %*
goto done
:missing
echo Missing app runtime. Extract the entire ZIP first.
popd
exit /b 2
:done
set "rc=%errorlevel%"
popd
exit /b %rc%
