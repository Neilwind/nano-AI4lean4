@echo off
setlocal
pushd "%~dp0" || exit /b 1
call nano.cmd doctor
set "rc=%errorlevel%"
popd
pause
exit /b %rc%
